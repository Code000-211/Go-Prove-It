package ldd

import (
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

func TestStructInputs(t *testing.T) {
	dir, err := os.MkdirTemp(".", "test-struct-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	write := func(name, src string) string {
		t.Helper()
		file := filepath.Join(dir, name)
		if err := os.WriteFile(file, []byte("package p\n"+src), 0600); err != nil {
			t.Fatal(err)
		}
		return file
	}
	write("types.go", `type Quota struct { active bool; Used, Limit uint8 }
type Other struct { Unsupported string }`)
	file := write("check.go", `func Fits(a, b Quota) bool {
		return (a).active && a.Used + b.Used <= a.Limit
	}`)
	c, err := Draft(file, "Fits")
	if err != nil {
		t.Fatal(err)
	}
	c.Expect = "a.active && a.Used + b.Used <= a.Limit"
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	if len(x.typeDecls) != 1 || !slices.Equal(x.names, []string{"a.active", "a.Used", "a.Limit", "b.active", "b.Used", "b.Limit"}) ||
		!slices.Equal(x.widths, []int{0, 8, 8, 0, 8, 8}) {
		t.Fatalf("unexpected flattened inputs: %v %v", x.names, x.widths)
	}
	// Field arithmetic wraps only on the Go side.
	args := []*big.Int{big.NewInt(1), big.NewInt(255), big.NewInt(0), big.NewInt(0), big.NewInt(1), big.NewInt(0)}
	if evaluate(x.impl, args).Sign() != 1 || evaluate(x.spec, args).Sign() != 0 {
		t.Fatal("expected 255 + 1 to overflow uint8 in the implementation only")
	}
	for _, spec := range []string{"a.unknown", "a.active.flag", "a", "pkg.active"} {
		c.Expect = spec
		if _, err := prepare(c); err == nil {
			t.Errorf("accepted invalid field expression %q", spec)
		}
	}

	write("check.go", "func Price(q struct { Cost uint64; Discount uint32; Tax uint16 }) uint64 { return q.Cost }")
	c, err = Draft(file, "Price")
	if err != nil {
		t.Fatal(err)
	}
	c.Expect = "q.Cost"
	x, err = prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(x.widths, []int{64, 32, 16}) {
		t.Fatalf("unexpected anonymous struct widths: %v", x.widths)
	}

	write("types.go", "type Alias = struct{ Value uint8 }; type Generic[T any] struct{ Value uint8 }")
	for _, typ := range []string{
		"Alias", "Generic", "Generic[uint8]", "Missing", "pkg.External", "*struct{ A bool }",
		"struct{ uint8 }", "struct{ _ bool }", "struct{ A, A bool }", "struct{ A *uint8 }",
		"struct{ A struct{ B bool } }", "struct{ A int8 }",
	} {
		write("check.go", "func F(s "+typ+") bool { return true }")
		if _, err := Draft(file, "F"); err == nil {
			t.Errorf("accepted invalid parameter type %s", typ)
		}
	}
}

func TestNamedFieldWidthIsPinned(t *testing.T) {
	dir, err := os.MkdirTemp(".", "test-fields-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	f := filepath.Join(dir, "f.go")
	write := func(width string) {
		if err := os.WriteFile(f, []byte("package p\ntype S struct{ N "+width+" }; func F(s S) bool { return s.N <= 255 }"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("uint64")
	c, err := Draft(f, "F")
	if err != nil || !slices.Equal(c.Fields, []string{"S.N uint64"}) {
		t.Fatal(c, err)
	}
	c.Expect = "true"
	write("uint8")
	if _, err := prepare(c); err == nil {
		t.Fatal("changing the domain without changing the contract must fail")
	}
}
