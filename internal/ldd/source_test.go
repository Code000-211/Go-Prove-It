package ldd

import (
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFragment(t *testing.T) {
	// Relative to cwd so source selection follows the CLI's actual rules.
	dir, err := os.MkdirTemp(".", "test-go-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	file := filepath.Join(dir, "f.go")
	write := func(src string) {
		if err := os.WriteFile(file, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	contract := Contract{File: file, Package: "p", Signature: "F(n uint8) uint8", Expect: "n"}
	for _, test := range []struct {
		body  string
		valid bool
	}{
		{"return n", true},
		{"return max(n, 5)", true},
		{"if n < 7 { return 7 }; return n", true},
		{"if n >= 9 { return 8 } else if n < 1 { return 1 } else { return n }", true},
		{"a := n + 1; return a - 1", true},
		{"panic(0); return n", false},
		{"for { }; return n", true}, // translated, then refuted by a checked cycle
		{"for { panic(0) }; return n", false},
		{"n++; return n", false},
		{"return n / 2", true},
		{"return n / n", false},
		{"return n * n", true},
		{"return n; return 0", false},
		{"if n > 3 { n:=n+1; return n }; return 0", false},
	} {
		write("package p\nfunc F(n uint8) uint8 { " + test.body + " }")
		_, err := prepare(contract)
		if (err == nil) != test.valid {
			t.Errorf("%s unexpected error state: %v", test.body, err)
		}
	}
	for _, s := range []string{
		"//go:build ignore\n\npackage p\nfunc F(n uint8) uint8{return n}",
		"package p\ntype uint8 = int\nfunc F(n uint8) uint8{return n}",
		"package p\nfunc F(n uint8) uint8{return uint8(len(\"x\"))}\nfunc len(string) int{return 7}",
		"package p\nfunc F(n uint64) uint64{return n}",
		"package q\nfunc F(n uint8) uint8{return n}",
		"package p\nfunc G(n uint8) uint8{return n}",
	} {
		write(s)
		if _, err := prepare(contract); err == nil {
			t.Errorf("accepted %s", s)
		}
	}
	write("package p\nfunc F(n uint8) uint8 { return (n + 1) - 1 }")
	for _, bad := range []string{"", "n < 5", "n // unchecked", "n + mystery", "n * true", "bad(n)", "n; sorry"} {
		contract.Expect = bad
		if _, err := prepare(contract); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
	contract.Expect = "choose(n < 7, min(n, 3), max(n, 8))"
	target, err := prepare(contract)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Count(target.impl.lean(), "% (2 ^ 8)") != 2 {
		t.Fatal(target.impl.lean())
	}
	for i := int64(0); i <= 255; i++ {
		args := []*big.Int{big.NewInt(i)}
		if evaluate(target.impl, args).Int64() != i {
			t.Fatalf("incorrect wrap for %d", i)
		}
	}
}

func TestProofAcknowledgement(t *testing.T) {
	for _, s := range []string{"", "'gpi1' depends on axioms: [propext]", "'gpi0' depends on axioms: [sorryAx]", "'gpi0' depends on axioms: [extra]"} {
		if acknowledged("gpi0", s) {
			t.Errorf("accepted %q", s)
		}
	}
}
