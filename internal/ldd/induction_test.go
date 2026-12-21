package ldd

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os/exec"
	"strings"
	"testing"
	"time"
)

func matchInduction(t *testing.T, source, expect string) (string, bool) {
	t.Helper()
	fs := token.NewFileSet()
	file, err := parser.ParseFile(fs, "case.go", "package p\nfunc F"+source, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Defs: make(map[*ast.Ident]types.Object), Uses: make(map[*ast.Ident]types.Object)}
	if _, err := (&types.Config{}).Check("p", fs, []*ast.File{file}, info); err != nil {
		t.Fatal(err)
	}
	x := target{contract: Contract{Expect: expect}, fn: file.Decls[0].(*ast.FuncDecl), info: info}
	return x.inductionProof()
}

func TestInduction(t *testing.T) {
	var batch strings.Builder
	for i, tc := range []struct{ src, expect string }{
		{"(xs []uint32) uint32 { var s uint32; for _, x := range xs { s += x }; return s }", "wrap32(sum(xs))"},
		{"(v []uint64) uint64 { total := uint64(0); for _, x := range v { total = x + total }; return total }", "wrap64(sum(v))"},
		{"(xs []uint16) uint16 { var s uint16; for i := range xs { s += xs[i] }; return s }", "wrap16(sum(xs))"},
		{"(xs []uint32) uint32 { var s uint32; for i:=0; i<len(xs); i++ { s = s + xs[i] }; return s }", "wrap32(sum(xs))"},
		{"(xs []uint8) uint8 { if len(xs)==0 { return 0 }; return xs[0] + F(xs[1:]) }", "wrap8(sum(xs))"},
		{"(n uint8) uint8 { if n == 0 { return 0 }; return 1 + F(n-1) }", "n"},
		{"(n uint16) uint16 { var s uint16; for n != 0 { s++; n-- }; return s }", "n"},
		{"(n uint32) uint32 { if n == 0 { return 0 }; return F(n-1) + n }", "wrap32(triangle(n))"},
		{"(n uint64) uint64 { var s uint64 = 0; for ; n > 0; n-- { s = s + n }; return s }", "wrap64(triangle(n))"},
	} {
		proof, ok := matchInduction(t, tc.src, tc.expect)
		if !ok || !strings.Contains(proof, "#print axioms gpiINDEX") {
			t.Fatalf("no proof for %s", tc.src)
		}
		batch.WriteString(strings.ReplaceAll(proof, "gpiINDEX", fmt.Sprintf("gpi%d", i)))
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean to kernel-check the generated induction proofs")
	}
	if log, err := runLean(context.Background(), "gpi0", batch.String(), 30*time.Second); err != nil {
		t.Fatalf("Lean rejected proof batch: %v\n%s", err, log)
	}
}

func TestInductionRejectsNearMisses(t *testing.T) {
	const list = "(xs []uint32) uint32 "
	const spec = "wrap32(sum(xs))"
	const good = list + "{ var s uint32; for _, x := range xs { s += x }; return s }"
	for _, tc := range []struct{ src, expect string }{
		{good, "sum(xs)"},
		{good, "wrap64(sum(xs))"},
		{good, "wrap32(sum(ys))"},
		{good, "wrap32(sum(xs...))"},
		{good, "wrap32(sum(xs)) // nope"},
		{list + "{ var s uint32 = 1; for _, x := range xs { s += x }; return s }", spec},
		{list + "{ var s uint32; for _, s := range xs { s += s }; return s }", spec},
		{list + "{ var s uint32; for _, x := range xs[1:] { s += x }; return s }", spec},
		{list + "{ var s uint32; for _, x := range xs { s -= x }; return s }", spec},
		{list + "{ var s uint32; for _, x := range xs { s += x; s++ }; return s }", spec},
		{list + "{ var s uint32; for i := range xs { s += xs[i+1] }; return s }", spec},
		{list + "{ var s uint32; for i := range xs { xs[i]++; s += xs[i] }; return s }", spec},
		{list + "{ var s uint32; for i:=1; i<len(xs); i++ { s += xs[i] }; return s }", spec},
		{list + "{ var s uint32; for i:=0; i<=len(xs); i++ { s += xs[i] }; return s }", spec},
		{list + "{ var s uint32; for i:=0; i<len(xs); i-- { s += xs[i] }; return s }", spec},
		{list + "{ var s uint32; for i:=0; i<len(xs); i++ { s += xs[0] }; return s }", spec},
		{list + "{ var s uint32; for i:=0; i<len(xs); i++ { s += xs[i] }; return s }\nfunc len([]uint32) int { return 1 }", spec},
		{list + "{ if len(xs)==0 { return 0 }; return xs[0] + F(xs[1:1]) }", spec},
		{list + "{ if len(xs)==0 { return 0 }; return xs[1] + F(xs[1:]) }", spec},
		{list + "{ if len(xs)==0 { return 0 }; return xs[0] + F(xs[1:]) }\nfunc len([]uint32) int { return 1 }", spec},
		{"(n uint8) uint8 { if n == 0 { return 0 }; return 1 + F(n) }", "n"},
		{"(n uint8) uint8 { if n == 0 { return 0 }; return n + F(n-1) }", "n"},
		{"(n uint8) uint8 { var s uint8; for n > 0 { n--; s += n }; return s }", "wrap8(triangle(n))"},
		{"(n uint8) uint8 { var s uint8; for ; n > 0; n++ { s++ }; return s }", "n"},
		{"(n uint8) uint8 { var s uint8; for n >= 0 { s++; n-- }; return s }", "n"},
	} {
		if _, ok := matchInduction(t, tc.src, tc.expect); ok {
			t.Errorf("unexpected induction for %s with %q", tc.src, tc.expect)
		}
	}
}
