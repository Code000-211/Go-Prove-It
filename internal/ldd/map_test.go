package ldd

import (
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

func mapTarget(t *testing.T, src, expect string) (*target, error) {
	t.Helper()
	dir, err := os.MkdirTemp(".", "test-map-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	file := filepath.Join(dir, "lookup.go")
	if err := os.WriteFile(file, []byte("package p\nfunc Lookup"+src), 0600); err != nil {
		t.Fatal(err)
	}
	c, err := Draft(file, "Lookup")
	if err != nil {
		return nil, err
	}
	c.Expect = expect
	return prepare(c)
}

func TestMapLookup(t *testing.T) {
	x, err := mapTarget(t, `(m map[uint8]uint8, k uint8) uint8 {
		v, ok := m[k]
		if ok { return v + 1 }
		return m[0]
	}`, "choose(has(m, k), m[(k)] + 1, m[0])")
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(x.names, []string{"k", "m[k].present", "m[k].value", "m[0].present", "m[0].value"}) {
		t.Fatal(x.names)
	}

	// Exhaust all small observations. The only restrictions are Go's zero
	// default for missing keys and consistency when k equals 0.
	for mask := 0; mask < 32; mask++ {
		args := make([]*big.Int, 5)
		for i := range args {
			args[i] = big.NewInt(int64(mask >> i & 1))
		}
		k, ok, v, zeroOK, zeroV := args[0].Sign(), args[1].Sign(), args[2].Sign(), args[3].Sign(), args[4].Sign()
		want := (ok == 1 || v == 0) && (zeroOK == 1 || zeroV == 0) && (k != 0 || ok == zeroOK && v == zeroV)
		valid := true
		for _, a := range x.assumptions {
			valid = valid && evaluate(a, args).Sign() != 0
		}
		if valid != want {
			t.Fatalf("inputs %v accepted=%t want %t", args, valid, want)
		}
		if valid && evaluate(x.impl, args).Cmp(evaluate(x.spec, args)) != 0 {
			t.Fatalf("unexpected result for %v", args)
		}
	}
	args := []*big.Int{big.NewInt(1), big.NewInt(1), big.NewInt(255), big.NewInt(0), big.NewInt(0)}
	if evaluate(x.impl, args).Int64() != 0 || evaluate(x.spec, args).Int64() != 256 {
		t.Fatal("machine arithmetic must wrap only on the Go side")
	}
}

func TestMapBoolean(t *testing.T) {
	x, err := mapTarget(t, `(m map[bool]bool) bool {
		v, ok := m[true]
		return ok && !v
	}`, "has(m, true) && !m[true]")
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct{ present, value, want int64 }{{0, 0, 0}, {1, 0, 1}, {1, 1, 0}} {
		args := []*big.Int{big.NewInt(test.present), big.NewInt(test.value)}
		if evaluate(x.impl, args).Int64() != test.want || evaluate(x.spec, args).Int64() != test.want {
			t.Fatal(test)
		}
	}
}

func TestIndependentMaps(t *testing.T) {
	x, err := mapTarget(t, "(m, n map[uint16]bool, k uint16) bool { return m[k] }", "n[k]")
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(x.names, []string{"k", "m[k].present", "m[k].value", "n[k].present", "n[k].value"}) {
		t.Fatal(x.names)
	}
	// A spec-only read cannot be presumed to match the implementation's map.
	args := []*big.Int{big.NewInt(8), big.NewInt(1), big.NewInt(1), big.NewInt(0), big.NewInt(0)}
	for _, a := range x.assumptions {
		if evaluate(a, args).Sign() == 0 {
			t.Fatalf("excluded legal map assignments: %s", a.lean())
		}
	}
	if evaluate(x.impl, args).Sign() == evaluate(x.spec, args).Sign() {
		t.Fatal("lookups in different maps must be independent")
	}
}

func TestUnsupportedMaps(t *testing.T) {
	for _, expect := range []string{"m[256]", "m[00]", "m[0x1]", "m[-1]", "m[true]", "m[wrongWidth]", "m[k+1]", "m[m[k]]", "missing[k]", "has(m)", "has(k, m)"} {
		if _, err := mapTarget(t, "(m map[uint8]bool, k uint8, wrongWidth uint16) bool { return m[k] }", expect); err == nil {
			t.Errorf("accepted invalid spec %s", expect)
		}
	}
	for _, src := range []string{
		"(m map[string]bool) bool { return true }",
		"(m map[uint64][]byte) bool { return true }",
		"(m map[uint8]bool, k uint8) bool { return m[k+1] }",
		"(m map[uint8]bool, k uint8) bool { m[k]=true; return m[k] }",
		"(m map[uint8]bool, k uint8) bool { x:=k; return m[x] }",
	} {
		if _, err := mapTarget(t, src, "true"); err == nil {
			t.Errorf("accepted unsupported Go %s", src)
		}
	}
}
