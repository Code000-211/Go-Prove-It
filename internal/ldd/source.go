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
	File      string `json:"file"`
	Package   string `json:"package"`
	Signature string `json:"signature"`
	Expect    string `json:"expect"`
}

type target struct {
	contract   Contract
	line       int
	hash       string
	names      []string
	widths     []int
	result     int
	fn         *ast.FuncDecl
	fs         *token.FileSet
	src        *ast.File
	info       *types.Info
	impl, spec *expr
}

var widths = map[string]int{"uint8": 8, "uint16": 16, "uint32": 32, "uint64": 64, "bool": 0}

func reserved(name string) bool {
	_, ok := widths[name]
	return ok || name == "false" || name == "true" || name == "min" || name == "max"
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
	var data []byte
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
		if f == base {
			src = tree
			data = b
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
	for _, imp := range src.Imports {
		n := path.Base(strings.Trim(imp.Path.Value, "\"`"))
		if imp.Name != nil {
			n = imp.Name.Name
		}
		if n == "." || reserved(n) {
			return nil, fmt.Errorf("unsupported import %s", imp.Path.Value)
		}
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
		line: fs.PositionFor(fn.Pos(), false).Line,
		hash: fmt.Sprintf("%x", sha256.Sum256(data)),
	}
	for _, f := range ft.Params.List {
		w, ok := widths[types.ExprString(f.Type)]
		if !ok || len(f.Names) == 0 {
			return nil, fmt.Errorf("expected named unsigned integers or booleans")
		}
		for _, id := range f.Names {
			if reserved(id.Name) || id.Name == "_" {
				return nil, fmt.Errorf("unsupported parameter %s", id)
			}
			t.names = append(t.names, id.Name)
			t.widths = append(t.widths, w)
		}
	}
	if len(t.names) > 32 {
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
	t.info = &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}}
	file := &ast.File{Name: t.src.Name, Package: t.src.Package, FileStart: t.src.FileStart, FileEnd: t.src.FileEnd, Decls: []ast.Decl{t.fn}}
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
	var err error
	t.impl, err = t.block(t.fn.Body.List, goVars)
	if err != nil {
		return err
	}
	if strings.Contains(t.contract.Expect, "//") || strings.Contains(t.contract.Expect, "/*") {
		return fmt.Errorf("comments are not allowed in expect")
	}
	expect, err := parser.ParseExpr(t.contract.Expect)
	if err != nil {
		return fmt.Errorf("invalid expect: %w", err)
	}
	t.spec, err = lowerExpr(expect, mathVars, nil)
	if err != nil {
		return fmt.Errorf("invalid expect: %w", err)
	}
	if (t.spec.bits == 0) != (t.result == 0) {
		return fmt.Errorf("expect has the wrong result type")
	}
	if !withinLimit(t.impl) || !withinLimit(t.spec) {
		return fmt.Errorf("expression exceeds 256 expanded nodes")
	}
	return nil
}
