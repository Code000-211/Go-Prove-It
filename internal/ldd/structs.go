package ldd

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"
)

// Each field of a value parameter is an independent scalar. Keep declaration
// order (including grouped fields) so witnesses can identify the original input.
func (t *target) addStruct(name string, typ ast.Expr) error {
	body := ast.Unparen(typ)
	if id, ok := body.(*ast.Ident); ok {
		decl := t.structs[id.Name]
		if decl == nil || decl.Assign.IsValid() || decl.TypeParams != nil {
			return fmt.Errorf("%s requires a unique, local, non-generic struct declaration for %s", name, id.Name)
		}
		body = ast.Unparen(decl.Type)
		if !slices.Contains(t.typeDecls, decl) {
			t.typeDecls = append(t.typeDecls, decl)
		}
	}
	st, ok := body.(*ast.StructType)
	if !ok {
		return fmt.Errorf("unsupported parameter type %s for %s", types.ExprString(typ), name)
	}
	seen := map[string]bool{}
	for _, field := range st.Fields.List {
		if len(field.Names) == 0 {
			return fmt.Errorf("embedded fields in %s are unsupported", name)
		}
		bits, ok := widths[types.ExprString(ast.Unparen(field.Type))]
		if !ok {
			return fmt.Errorf("%s.%s must have type bool, uint8, uint16, uint32 or uint64", name, field.Names[0])
		}
		for _, id := range field.Names {
			if id.Name == "_" || seen[id.Name] {
				return fmt.Errorf("blank or duplicate field %s.%s", name, id.Name)
			}
			seen[id.Name] = true
			t.addInput(name+"."+id.Name, bits)
		}
	}
	return nil
}

func fieldExpr(v *ast.SelectorExpr, vars map[string]*expr) (*expr, error) {
	if id, ok := ast.Unparen(v.X).(*ast.Ident); ok {
		if field := vars[id.Name+"."+v.Sel.Name]; field != nil {
			return field, nil
		}
	}
	return nil, fmt.Errorf("expected a direct struct parameter field, got %s", types.ExprString(v))
}
