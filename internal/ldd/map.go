package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
)

// A read-only map is observed only at the keys used by either expression.
// Every consistent set of observations describes a possible finite Go map.
type mapParam struct {
	keyBits, valueBits int
	reads              []mapEntry
}

type mapEntry struct {
	name                string
	key, present, value *expr
}

func (t *target) addMap(name string, typ *ast.MapType) error {
	k, keyOK := widths[types.ExprString(ast.Unparen(typ.Key))]
	v, valueOK := widths[types.ExprString(ast.Unparen(typ.Value))]
	if !keyOK || !valueOK {
		return fmt.Errorf("%s requires scalar map keys and values (bool, uint8, uint16, uint32 or uint64)", name)
	}
	t.tables[name] = &mapParam{keyBits: k, valueBits: v}
	return nil
}

// Check the original parameter width even in specifications, where integer
// variables otherwise stand for unbounded naturals.
func (t *target) mapKey(index ast.Expr, bits int, vars map[string]*expr) (*expr, error) {
	switch k := index.(type) {
	case *ast.Ident:
		if bits == 0 && (k.Name == "true" || k.Name == "false") {
			return &expr{op: "lit", value: k.Name}, nil
		}
		if x := vars[k.Name]; x != nil && x.op == "var" && t.names[x.index] == k.Name && t.widths[x.index] == bits {
			return x, nil
		}
	case *ast.BasicLit:
		if bits > 0 && k.Kind == token.INT && (len(k.Value) <= 1 || k.Value[0] != '0') {
			if n, err := strconv.ParseUint(k.Value, 10, bits); err == nil {
				return num(n, bits), nil
			}
		}
	}
	return nil, fmt.Errorf("expected a matching scalar parameter or in-range decimal or boolean literal as map key, got %s", types.ExprString(index))
}

func (t *target) mapRead(v *ast.IndexExpr, vars map[string]*expr, info *types.Info) (value, present *expr, err error) {
	table := ident(v.X)
	m := t.tables[table]
	if m == nil {
		return nil, nil, fmt.Errorf("expected direct map parameter read, got %s", types.ExprString(v))
	}
	index := ast.Unparen(v.Index)
	key, err := t.mapKey(index, m.keyBits, vars)
	if err != nil {
		return nil, nil, err
	}
	name := table + "[" + types.ExprString(index) + "]"
	for _, r := range m.reads {
		if r.name == name {
			value, present = r.value, r.present
			break
		}
	}
	if value == nil {
		if len(t.names)+2 > 32 {
			return nil, nil, fmt.Errorf("map lookup %s exceeds 32 symbolic inputs", name)
		}
		t.addInput(name+".present", 0)
		present = &expr{op: "var", index: len(t.names) - 1}
		t.addInput(name+".value", m.valueBits)
		value = &expr{op: "var", bits: m.valueBits, index: len(t.names) - 1}

		// Missing keys (including every key in a nil map) yield the zero
		// value. A present key may also hold zero.
		t.assumptions = append(t.assumptions, node("||", 0, present, node("==", 0, value, zero(m.valueBits))))
		// Syntactically different keys can alias at runtime.
		for _, r := range m.reads {
			if key.op == "lit" && r.key.op == "lit" {
				continue
			}
			same := node("&&", 0, node("==", 0, present, r.present), node("==", 0, value, r.value))
			t.assumptions = append(t.assumptions, node("||", 0, node("!=", 0, key, r.key), same))
		}
		m.reads = append(m.reads, mapEntry{name, key, present, value})
	}
	if info == nil && value.bits > 0 {
		value = &expr{op: "var", bits: -1, index: value.index}
	}
	return value, present, nil
}
