package ldd

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/build"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"
)

// Contract pins a target independently of the implementation under review.
type Contract struct {
	File       string            `json:"file"`
	Package    string            `json:"package"`
	Signature  string            `json:"signature"`
	Expect     string            `json:"expect"`
	Fields     []string          `json:"fields,omitempty"`
	Max        map[string]uint64 `json:"max,omitempty"`
	Loops      []LoopHint        `json:"loops,omitempty"`
	Recurrence *Recurrence       `json:"recurrence,omitempty"`
}

type target struct {
	contract           Contract
	line               int
	hash               string
	names              []string
	widths             []int
	result             int
	fn                 *ast.FuncDecl
	fs                 *token.FileSet
	src                *ast.File
	info               *types.Info
	impl, spec         *expr
	structs            map[string]*ast.TypeSpec
	typeDecls          []*ast.TypeSpec
	tables             map[string]*mapParam
	sequences          map[string]*sequence
	aggregates         map[string]bool
	assumptions        []*expr
	path               *expr
	safety, specSafety []*expr
	induction          string
	folds              []*expr
	scope              *loopScope
	indexed            bool
	recursive          *expr
	forked             bool
	flow               *flow
	series             *series
	hint               *flowHead
}

var widths = map[string]int{"uint8": 8, "uint16": 16, "uint32": 32, "uint64": 64, "bool": 0}

func reserved(name string) bool {
	_, ok := widths[name]
	return ok || name == "false" || name == "true" || name == "min" || name == "max" || name == "len" || name == "make" || name == "int"
}

// Only check a closed function. No application imports, init code, generators
// or tests are run to discover its meaning.
func load(file, name string) (*target, error) {
	if !filepath.IsLocal(file) || !token.IsIdentifier(name) || name == "_" || name == "init" {
		return nil, fmt.Errorf("expected a local source path and a function name")
	}
	dir, base := filepath.Dir(file), filepath.Base(file)
	pkg, err := build.Default.ImportDir(dir, 0)
	if err != nil {
		return nil, err
	}
	if !slices.Contains(pkg.GoFiles, base) {
		return nil, fmt.Errorf("%s is not an active, non-test, non-cgo Go file", file)
	}
	fs := token.NewFileSet()
	var src *ast.File
	var fn *ast.FuncDecl

	structs := map[string]*ast.TypeSpec{}
	typeFiles := map[*ast.TypeSpec]*ast.File{}
	fileHashes := map[*ast.File][32]byte{}
	for _, f := range append(slices.Clone(pkg.GoFiles), pkg.CgoFiles...) {
		p := filepath.Join(dir, f)
		b, err := os.ReadFile(p)
		if err != nil {
			return nil, err
		}
		tree, err := parser.ParseFile(fs, p, b, parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		fileHashes[tree] = sha256.Sum256(b)
		if f == base {
			src = tree
		}
		// Isolating a function must not change what a built-in means.
		for _, d := range tree.Decls {
			var ids []*ast.Ident
			switch v := d.(type) {
			case *ast.FuncDecl:
				if v.Recv == nil {
					if v.Name.Name == name {
						if fn != nil {
							return nil, fmt.Errorf("duplicate function %s", name)
						}
						fn = v
						if f != base {
							return nil, fmt.Errorf("%s is declared in %s instead of %s", name, f, base)
						}
					}
					ids = append(ids, v.Name)
				}
			case *ast.GenDecl:
				for _, s := range v.Specs {
					switch s := s.(type) {
					case *ast.TypeSpec:
						if _, exists := structs[s.Name.Name]; exists {
							structs[s.Name.Name] = nil
						} else {
							structs[s.Name.Name] = s
							typeFiles[s] = tree
						}
						ids = append(ids, s.Name)
					case *ast.ValueSpec:
						ids = append(ids, s.Names...)
					}
				}
			}
			for _, id := range ids {
				if reserved(id.Name) {
					return nil, fmt.Errorf("%s shadows %s", p, id)
				}
			}
		}
	}
	checkImports := func(tree *ast.File) error {
		for _, imp := range tree.Imports {
			n := path.Base(strings.Trim(imp.Path.Value, "\"`"))
			if imp.Name != nil {
				n = imp.Name.Name
			}
			if n == "." || reserved(n) {
				return fmt.Errorf("unsupported import %s", imp.Path.Value)
			}
		}
		return nil
	}
	if err := checkImports(src); err != nil {
		return nil, err
	}
	if fn == nil || fn.Body == nil {
		return nil, fmt.Errorf("missing top-level function %s", name)
	}
	ft := fn.Type
	if ft.TypeParams != nil || ft.Results == nil || len(ft.Results.List) != 1 || len(ft.Results.List[0].Names) != 0 {
		return nil, fmt.Errorf("expected one unnamed result and no type parameters")
	}
	var sig bytes.Buffer
	if err := format.Node(&sig, fs, ft); err != nil {
		return nil, err
	}
	t := &target{
		contract: Contract{File: file, Package: src.Name.Name, Signature: name + strings.TrimPrefix(sig.String(), "func")},
		fs:       fs, src: src, fn: fn,
		line:    fs.PositionFor(fn.Pos(), false).Line,
		hash:    fmt.Sprintf("%x", fileHashes[src]),
		structs: structs, tables: map[string]*mapParam{}, sequences: map[string]*sequence{}, aggregates: map[string]bool{},
	}
	seen := map[string]bool{}
	for _, f := range ft.Params.List {
		if len(f.Names) == 0 {
			return nil, fmt.Errorf("expected named parameters")
		}
		for _, id := range f.Names {
			n := id.Name
			if reserved(n) || n == "_" || seen[n] {
				return nil, fmt.Errorf("invalid or duplicate parameter %s", n)
			}
			seen[n] = true
			if w, ok := widths[types.ExprString(ast.Unparen(f.Type))]; ok {
				t.addInput(n, w)
				continue
			}
			t.aggregates[n] = true
			switch typ := ast.Unparen(f.Type).(type) {
			case *ast.ArrayType:
				err = t.addSlice(n, typ)
			case *ast.MapType:
				err = t.addMap(n, typ)
			default:
				err = t.addStruct(n, typ)
			}
			if err != nil {
				return nil, err
			}
		}
	}
	for _, decl := range t.typeDecls {
		// Pin each named scalar field as part of the reviewed input domain.
		st := ast.Unparen(decl.Type).(*ast.StructType)
		for _, field := range st.Fields.List {
			for _, id := range field.Names {
				t.contract.Fields = append(t.contract.Fields, decl.Name.Name+"."+id.Name+" "+types.ExprString(ast.Unparen(field.Type)))
			}
		}
		if other := typeFiles[decl]; other != src {
			if err := checkImports(other); err != nil {
				return nil, err
			}
			t.hash = fmt.Sprintf("%x", sha256.Sum256([]byte(fmt.Sprintf("%s:%s:%x", t.hash, decl.Name, fileHashes[other]))))
		}
	}
	if len(seen) > 32 || len(t.names) > 32 {
		return nil, fmt.Errorf("maximum of 32 parameters exceeded")
	}
	w, ok := widths[types.ExprString(ft.Results.List[0].Type)]
	if !ok {
		return nil, fmt.Errorf("unsupported result type")
	}
	t.result = w
	return t, nil
}

// Draft records the current API. The caller must supply the intended behavior.
func Draft(file, name string) (Contract, error) {
	t, err := load(file, name)
	if err != nil {
		return Contract{}, err
	}
	return t.contract, nil
}

func (t *target) lower() error {
	if t.contract.Expect == "" {
		return fmt.Errorf("empty expect, describe the intended behavior independently")
	}
	t.info = &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	file := &ast.File{Name: t.src.Name, Package: t.src.Package, FileStart: t.src.FileStart, FileEnd: t.src.FileEnd, Decls: []ast.Decl{t.fn}}
	for _, decl := range t.typeDecls {
		file.Decls = append(file.Decls, &ast.GenDecl{Tok: token.TYPE, TokPos: decl.Pos(), Specs: []ast.Spec{decl}})
	}
	cfg := types.Config{Sizes: types.SizesFor(build.Default.Compiler, build.Default.GOARCH)}
	if cfg.Sizes == nil {
		return fmt.Errorf("unsupported target architecture %s", build.Default.GOARCH)
	}
	if _, err := cfg.Check("target", t.fs, []*ast.File{file}, t.info); err != nil {
		return fmt.Errorf("function must type-check in isolation: %w", err)
	}
	goVars, mathVars := map[string]*expr{}, map[string]*expr{}
	for i, n := range t.names {
		w := t.widths[i]
		goVars[n] = &expr{op: "var", index: i, bits: w}
		if w != 0 {
			w = -1
		}
		mathVars[n] = &expr{op: "var", index: i, bits: w}
	}
	if err := t.setLimits(goVars); err != nil {
		return err
	}
	if strings.Contains(t.contract.Expect, "//") || strings.Contains(t.contract.Expect, "/*") {
		return fmt.Errorf("comments are not allowed in expect")
	}
	expect, err := parser.ParseExpr(t.contract.Expect)
	if err != nil {
		return fmt.Errorf("invalid expect: %w", err)
	}
	if proof, ok := t.inductionProof(); ok && len(t.contract.Loops) == 0 && t.contract.Recurrence == nil {
		t.induction = proof
		return nil
	}
	// An induction index can visit arbitrarily many positions. Model
	// slice contents by a function on indices in those proofs.
	if len(t.sequences) > 0 {
		ast.Inspect(t.fn.Body, func(n ast.Node) bool {
			switch n.(type) {
			case *ast.ForStmt, *ast.RangeStmt:
				t.indexed = true
			}
			return !t.indexed
		})
		ast.Inspect(expect, func(n ast.Node) bool {
			if call, ok := n.(*ast.CallExpr); ok && (ident(call.Fun) == "sum" || ident(call.Fun) == "contains" || ident(call.Fun) == "indexOf") {
				t.indexed = true
			}
			return !t.indexed
		})
	}
	if err := t.lowerForks(); err != nil {
		return err
	}

	if t.needsFlow() || t.contract.Recurrence != nil {
		t.indexed = len(t.sequences) > 0
		err = t.lowerFlow(goVars)
	} else {
		t.impl, err = t.lowerBody(goVars)
	}
	if err != nil {
		return err
	}
	if err := t.lowerSeries(mathVars); err != nil {
		return err
	}
	t.spec, err = t.lowerExpr(expect, mathVars, nil)
	if err != nil {
		return fmt.Errorf("invalid expect: %w", err)
	}
	if (t.spec.bits == 0) != (t.result == 0) {
		return fmt.Errorf("expect has the wrong result type")
	}
	if t.flow != nil {
		if err := t.flowInvariants(mathVars); err != nil {
			return err
		}
	}
	if len(t.names) > 32 {
		return fmt.Errorf("maximum of 32 symbolic inputs exceeded")
	}
	for _, set := range [][]*expr{t.assumptions, t.safety, t.specSafety} {
		for _, cond := range set {
			if !withinLimit(cond) {
				return fmt.Errorf("condition exceeds 256 expanded nodes")
			}
		}
	}
	for _, fold := range t.folds {
		if !withinLimit(fold) {
			return fmt.Errorf("recurrence exceeds 256 expanded nodes")
		}
	}
	if t.impl != nil && !withinLimit(t.impl) || !withinLimit(t.spec) {
		return fmt.Errorf("expression exceeds 256 expanded nodes")
	}
	return nil
}

func (t *target) scalarOnly() bool { return len(t.aggregates) == 0 }

func (t *target) addInput(name string, bits int) {
	t.names = append(t.names, name)
	t.widths = append(t.widths, bits)
}

func (t *target) setLimits(vars map[string]*expr) error {
	keys := make([]string, 0, len(t.contract.Max))
	for k := range t.contract.Max {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	for _, k := range keys {
		max := t.contract.Max[k]
		v := vars[k]
		if seq := t.sequences[k]; seq != nil {
			v = seq.length
		}
		if !token.IsIdentifier(k) || v == nil || v.bits <= 0 || (v.bits < 64 && max >= uint64(1)<<v.bits) {
			return fmt.Errorf("invalid maximum for %q", k)
		}
		t.assumptions = append(t.assumptions, node("<=", 0, v, num(max, v.bits)))
	}
	return nil
}
