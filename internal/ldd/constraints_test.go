package ldd

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestWitnessRespectsAssumptions(t *testing.T) {
	n := &expr{op: "var", bits: 8}
	x := &target{widths: []int{8}, impl: node("+", 8, n, num(1, 8)), spec: node("+", -1, n, num(1, -1)),
		result: 8, assumptions: []*expr{node("<=", 0, n, num(254, 8))}}
	hints := [][]string{{"255"}}
	if in, _, _ := x.findWitness(hints); in != nil {
		t.Fatalf("reported overflow outside the domain: %v", in)
	}
	// Even if the search returned a bad hint, the kernel must reject it.
	if _, err := exec.LookPath("lean"); err == nil {
		proof := x.refutation(hints[0], "0", "256")
		log, err := runLean(context.Background(), "witness", proof, 20*time.Second)
		if err == nil || !strings.Contains(log, "decide") {
			t.Fatalf("expected the bound to reject this refutation: %v %s", err, log)
		}
	}
	x.assumptions = nil
	if in, got, want := x.findWitness(hints); in == nil || in[0] != "255" || got != "0" || want != "256" {
		t.Fatalf("expected overflow at 255: %v %s %s", in, got, want)
	}
	x.spec = &expr{op: "wrap", index: 8, bits: -1, args: []*expr{x.spec}}
	if in, _, _ := x.findWitness(hints); in != nil {
		t.Fatalf("explicit wrap must agree: %v", in)
	}
}

func TestLeanConstraints(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean to check proofs and concrete refutations")
	}
	dir, err := os.MkdirTemp(".", "test-constraints-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	file := filepath.Join(dir, "check.go")
	check := func(src, expect string, limit map[string]uint64) Result {
		t.Helper()
		if err := os.WriteFile(file, []byte("package p\nfunc F"+src), 0600); err != nil {
			t.Fatal(err)
		}
		c, err := Draft(file, "F")
		if err != nil {
			t.Fatal(err)
		}
		c.Expect, c.Max = expect, limit
		return Check(context.Background(), c, 0, 20*time.Second)
	}
	const (
		unguarded = "(xs []uint8) uint8 { return xs[0] }"
		guarded   = "(xs []uint8) uint8 { if len(xs)==0 { return 0 }; return xs[0] }"
		total     = "choose(len(xs)==0, 0, xs[0])"
	)
	if r := check(unguarded, total, nil); r.Status != "counterexample" || r.Inputs["len(xs)"] != "0" || r.Got != "panic" || r.Want != "0" {
		t.Fatalf("missed empty slice panic: %+v", r)
	}
	if r := check(guarded, "xs[0]", nil); r.Status != "unsupported" || r.Inputs["len(xs)"] != "0" || !strings.Contains(r.Detail, "out of bounds") {
		t.Fatalf("missed invalid spec index: %+v", r)
	}
	if r := check("(m map[uint8]uint8, a, b uint8) bool { return a != b || m[a] == m[b] }", "true", nil); r.Status != "proved" {
		t.Fatalf("key aliasing: %+v", r)
	}
	if r := check("(n uint8) uint8 { return n+1 }", "n+1", map[string]uint64{"n": 254}); r.Status != "proved" || r.Model != "bounded" {
		t.Fatalf("max bound: %+v", r)
	}
}
