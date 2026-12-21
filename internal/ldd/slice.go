package ldd

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/token"
	"go/types"
	"slices"
	"strconv"
)

type sequence struct {
	length  *expr
	elem    int
	reads   []sliceRead
	samples []*expr
}
type sliceRead struct{ index, value *expr }

func num(n uint64, bits int) *expr {
	return &expr{op: "lit", value: strconv.FormatUint(n, 10), bits: bits}
}
func zero(bits int) *expr {
	if bits == 0 {
		return &expr{op: "lit", value: "false"}
	}
	return num(0, bits)
}

// Signed ints are confined to nonnegative lengths, indices and comparisons.
var indexBits = func() int {
	sizes := types.SizesFor(build.Default.Compiler, build.Default.GOARCH)
	if sizes == nil {
		return 0
	} // lower rejects unknown target architectures.
	return int(8*sizes.Sizeof(types.Typ[types.Int])) - 1
}()

func (t *target) addSlice(name string, typ *ast.ArrayType) error {
	w, ok := widths[types.ExprString(ast.Unparen(typ.Elt))]
	if typ.Len != nil || !ok {
		return fmt.Errorf("%s must be a slice of unsigned integers or booleans", name)
	}
	t.sequences[name] = &sequence{length: &expr{op: "var", index: len(t.names), bits: indexBits}, elem: w}
	t.addInput("len("+name+")", indexBits)
	return nil
}

// Conditions are obligations, not assumptions. A guarded read must be safe
// whenever evaluation reaches it, including short-circuit evaluation.
func (t *target) require(cond *expr, spec bool) {
	if t.path != nil {
		cond = node("||", 0, node("!", 0, t.path), cond)
	}
	if spec {
		t.specSafety = append(t.specSafety, cond)
	} else {
		t.safety = append(t.safety, cond)
	}
}
func (t *target) under(cond *expr, fn func() (*expr, error)) (*expr, error) {
	prev := t.path
	if prev != nil {
		cond = node("&&", 0, prev, cond)
	}
	t.path = cond
	defer func() { t.path = prev }()
	return fn()
}

func ident(e ast.Expr) string {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		return id.Name
	}
	return ""
}

func (t *target) index(v *ast.IndexExpr, vars map[string]*expr, info *types.Info) (*expr, error) {
	name := ident(v.X)
	seq := t.sequences[name]
	if seq == nil {
		value, _, err := t.mapRead(v, vars, info)
		return value, err
	}
	var idx *expr
	var err error
	switch x := ast.Unparen(v.Index).(type) {
	case *ast.BasicLit:
		idx, err = indexLiteral(x)
	case *ast.Ident:
		idx = vars[x.Name]
	case *ast.BinaryExpr:
		// len(xs)-k can be negative in Go. Check the lower bound first.
		if call, ok := ast.Unparen(x.X).(*ast.CallExpr); ok && ident(call.Fun) == "len" && len(call.Args) == 1 && !call.Ellipsis.IsValid() && ident(call.Args[0]) == name && x.Op == token.SUB {
			var k *expr
			k, err = indexLiteral(x.Y)
			if err == nil {
				t.require(node(">=", 0, seq.length, k), info == nil)
				idx = node("-", -1, seq.length, k)
			}
		}
	}
	if err != nil {
		return nil, err
	}
	if idx == nil || idx.bits == 0 {
		return nil, fmt.Errorf("expected a nonnegative index variable, decimal index or len(%s)-constant", name)
	}
	t.require(node("<", 0, idx, seq.length), info == nil)
	return t.observe(name, idx, info == nil)
}

func indexLiteral(x ast.Expr) (*expr, error) {
	lit, ok := ast.Unparen(x).(*ast.BasicLit)
	if !ok || lit.Kind != token.INT || len(lit.Value) > 1 && lit.Value[0] == '0' {
		return nil, fmt.Errorf("expected unsigned decimal index")
	}
	n, err := strconv.ParseUint(lit.Value, 10, indexBits)
	if err != nil {
		return nil, err
	}
	return num(n, indexBits), nil
}

// A slice of any length is observed at finitely many positions. Distinct
// expressions may address the same element. Constrain those observations.
func (t *target) observe(name string, idx *expr, spec bool) (*expr, error) {
	s := t.sequences[name]
	if t.indexed {
		w := s.elem
		if spec && w != 0 {
			w = -1
		}
		return &expr{op: "read", bits: w, index: s.length.index, args: []*expr{idx}}, nil
	}
	if !withinLimit(idx) {
		return nil, fmt.Errorf("index expression too large")
	}
	var val *expr
	for _, r := range s.reads {
		if r.index.lean() == idx.lean() {
			val = r.value
			break
		}
	}
	if val == nil {
		if len(t.names) >= 32 {
			return nil, fmt.Errorf("too many symbolic inputs for slice %s", name)
		}
		label := idx.lean()
		if idx.op == "var" {
			label = t.names[idx.index]
		}
		val = &expr{op: "var", index: len(t.names), bits: s.elem}
		t.addInput(name+"["+label+"]", s.elem)
		for _, r := range s.reads {
			if idx.op == "lit" && r.index.op == "lit" {
				continue
			}
			t.assumptions = append(t.assumptions, node("||", 0, node("!=", 0, idx, r.index), node("==", 0, val, r.value)))
		}
		s.reads = append(s.reads, sliceRead{idx, val})
	}
	if spec && val.bits != 0 {
		return &expr{op: "var", index: val.index, bits: -1}, nil
	}
	return val, nil
}

func (t *target) sliceSum(name string) (*expr, error) {
	s := t.sequences[name]
	if s == nil || s.elem == 0 || !t.indexed {
		return nil, fmt.Errorf("sum needs a numeric slice input")
	}
	return &expr{op: "sum", bits: -1, index: s.length.index, args: []*expr{s.length}}, nil
}

// On proof failure only, try concrete sequences. The kernel receives exactly
// these values and a zero tail. No sampling participates in the induction.
func (t *target) sampleSlices() func() {
	if !t.indexed {
		return func() {}
	}
	names, widths := t.names, t.widths
	original := make(map[*expr][]*expr)
	samples := map[int][]*expr{}
	for _, s := range t.orderedSequences() {
		for j := 0; j < 3; j++ {
			s.samples = append(s.samples, &expr{op: "var", index: len(t.names), bits: s.elem})
			label := t.names[s.length.index]
			t.addInput(fmt.Sprintf("%s[%d]", label[4:len(label)-1], j), s.elem)
		}
		samples[s.length.index] = s.samples
	}
	seenExpr := map[*expr]bool{}
	var visit func(*expr)
	visit = func(e *expr) {
		if seenExpr[e] {
			return
		}
		seenExpr[e] = true
		if (e.op == "read" || e.op == "sum") && len(e.args) == 1 || e.op == "find" && len(e.args) == 2 {
			original[e] = e.args
			e.args = append(e.args, samples[e.index]...)
		}
		for _, a := range e.args {
			visit(a)
		}
	}
	visit(t.spec)
	if t.flow != nil {
		t.flow.expressions(visit)
	} else {
		visit(t.impl)
	}
	if t.series != nil {
		for _, x := range t.series.base {
			visit(x)
		}
		for _, x := range t.series.step {
			visit(x)
		}
	}
	for _, set := range [][]*expr{t.safety, t.specSafety, t.assumptions} {
		for _, c := range set {
			visit(c)
		}
	}
	// A later proof attempt must use the original symbolic slices.
	return func() {
		t.names, t.widths = names, widths
		for e, args := range original {
			e.args = args
		}
		for _, s := range t.sequences {
			s.samples = nil
		}
	}
}

func (t *target) orderedSequences() []*sequence {
	var out []*sequence
	if t.indexed {
		for _, s := range t.sequences {
			out = append(out, s)
		}
		slices.SortFunc(out, func(a, b *sequence) int { return a.length.index - b.length.index })
	}
	return out
}
