package ldd

import (
	"context"
	"fmt"
	"math/big"
	"os/exec"
	"strconv"
	"strings"
	"testing"
	"time"
)

func TestNestedExecution(t *testing.T) {
	// Compare the diagnostic interpreter to compiled Go. The inner loop
	// reads both indices and a changing outer accumulator. The row-local
	// seed must be recomputed even if the previous row wrapped.
	c := exampleContract(t, `(n, m, seed uint8) uint8 {
		s := seed
		for i := range n {
			row := i
			for j := range m {
				if j < i { row += s } else { row += j }
				s++
			}
			s += row
		}
		return s
	}`, "0", nil)
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []uint8{0, 1, 3, 18} {
		for _, m := range []uint8{0, 1, 4, 17} {
			for _, seed := range []uint8{0, 127, 255} {
				s := seed
				for i := range n {
					row := i
					for j := range m {
						if j < i {
							row += s
						} else {
							row += j
						}
						s++
					}
					s += row
				}
				got := evaluate(x.impl, []*big.Int{big.NewInt(int64(n)), big.NewInt(int64(m)), big.NewInt(int64(seed))})
				if got == nil || got.Uint64() != uint64(s) {
					t.Fatalf("F(%d, %d, %d) = %v, want %d", n, m, seed, got, s)
				}
			}
		}
	}
}

func TestNestedScope(t *testing.T) {
	for _, src := range []string{
		"(n uint8) uint8 {var s uint8;for i:=range n {for i:=range n {s+=i};s+=i};return s}",
		"(n uint8) uint8 {var s uint8;for range n {for j:=uint8(0);j<=n;j++ {s++}};return s}",
		"(n,m uint8) uint8 {var s uint8;for i:=range n {for j:=uint8(0);j<min(i,m);j++ {m++;s++}};return s}",
		"(n uint8) uint8 {var s uint8;for range n {for range n+1 {s++}};return s}",
		"(xs []uint8) uint8 {var s uint8;for _,v:=range xs {for range v {v++;s++}};return s}",
		"(n uint8) uint8 {var s uint8;outer: for i:=range n {for range n {if s>1 {continue outer};i++;s++}};return s}",
	} {
		if _, err := prepare(exampleContract(t, src, "0", nil)); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
}

func TestInferredInvariants(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	cases := []struct {
		src, expect string
		limits      map[string]uint64
	}{
		{"(n, m uint32) uint32 {var s uint32;for range n {for range m {s++}};return s}", "n*m", map[string]uint64{"n": 200, "m": 500}},
		{"(n uint64) uint64 {var s uint64;for i:=range n {for range i {s++}};return s}", "wrap64(triangle(n-1))", nil},
		{"(n uint32) uint64 {var s uint64;for i:=range n {for range i+1 {s++}};return s}", "triangle(n)", nil},
		{"(n, m, seed uint32) uint32 {s:=seed;for range n {for range m{s++};for range m{s+=2}};return s}", "wrap32(seed+3*n*m)", nil},
		{"(n, m uint32) uint32 {var s uint32;for i:=range n {for j:=range m {s+=i+j}};return s}", "wrap32(m*triangle(n-1)+n*triangle(m-1))", nil},
		{"(n uint32) uint32 {var s uint32;odd:=uint32(1);for range n{s+=odd;odd+=2};return s+odd}", "wrap32((n+1)*(n+1))", nil},
		{"(n uint32) uint32 {var a uint32;var b uint32;for range n {b+=a;a++};return a+b}", "wrap32(triangle(n))", nil},
		{"(n, m uint32) uint32 {var s uint32;for i:=range n {for j:=range m {if j<i{s++}}};return s}", "wrap32(triangle(min(n,m)-1)+(n-m)*m)", nil},
		{"(xs []uint32) uint32 {var s uint32;for i:=range xs {for range xs[i] {s++}};return s}", "wrap32(sum(xs))", nil},
		{"(n, m uint32) uint32 {var s uint32;for i:=range n {for range min(i,m) {s++}};return s}", "wrap32(triangle(min(n,m)-1)+(n-m)*m)", nil},
		{"(n uint32, xs []uint32) uint32 {var s uint32;for range n {for j:=range xs {s+=xs[j]}};return s}", "wrap32(n*sum(xs))", nil},
		{"(n, m uint32, b bool) uint32 {var s uint32;for range n {for range m{if b{s++}else{s+=2}}};return s}", "choose(b,wrap32(n*m),wrap32(2*n*m))", nil},
	}
	var batch strings.Builder
	for i, tc := range cases {
		c := exampleContract(t, tc.src, tc.expect, tc.limits)
		proof, err := Proof(c, i)
		if err != nil {
			t.Fatalf("%s: %v", tc.src, err)
		}
		if strings.Count(proof, "induction _k with") != strings.Count(tc.src, "for ") {
			t.Fatalf("expected one induction per loop for %s", tc.src)
		}
		batch.WriteString(proof)
	}
	log, err := runLean(context.Background(), "gpi0", batch.String(), 90*time.Second)
	if err != nil {
		t.Errorf("Lean: %v\n%.2000s", err, log)
	}
	for i, tc := range cases {
		if !acknowledged(fmt.Sprintf("gpi%d", i), log) {
			t.Errorf("missing valid proof for %s", tc.src)
		}
	}
}

func TestNestedFailures(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	check := func(t *testing.T, body, expect string) Result {
		t.Helper()
		c := exampleContract(t, body, expect, nil)
		return Check(context.Background(), c, 0, 20*time.Second)
	}
	input := func(t *testing.T, r Result, name string) uint64 {
		t.Helper()
		n, err := strconv.ParseUint(r.Inputs[name], 10, 64)
		if err != nil {
			t.Fatalf("missing witness input %s in %+v", name, r)
		}
		return n
	}
	t.Run("missed column", func(t *testing.T) {
		r := check(t, "(n,m uint8) uint8 {var s uint8;for range n {for j:=range m {if j!=17{s++}}};return s}", "wrap8(n*m)")
		n, m := input(t, r, "n"), input(t, r, "m")
		if r.Status != "counterexample" || n == 0 || m <= 17 || r.Got != fmt.Sprint(uint8(n*(m-1))) || r.Want != fmt.Sprint(uint8(n*m)) {
			t.Fatalf("expected a missed increment after column 17, got %+v", r)
		}
	})
	t.Run("overflow", func(t *testing.T) {
		r := check(t, "(n,m uint8) uint8 {var s uint8;for range n {for range m {s++}};return s}", "n*m")
		area := input(t, r, "n") * input(t, r, "m")
		if r.Status != "counterexample" || area < 256 || r.Got != fmt.Sprint(uint8(area)) || r.Want != fmt.Sprint(area) {
			t.Fatalf("expected overflow of a product, got %+v", r)
		}
	})
	t.Run("unsafe read in an unused loop", func(t *testing.T) {
		r := check(t, "(n,m uint8,xs []bool) uint8 {for i:=range n {for range m {if xs[i] {}}};return 0}", "0")
		if r.Status != "counterexample" || r.Got != panicResult || input(t, r, "m") == 0 || input(t, r, "n") <= input(t, r, "len(xs)") {
			t.Fatalf("expected a reachable out-of-bounds read, got %+v", r)
		}
	})
	t.Run("same assignment in both branches", func(t *testing.T) {
		r := check(t, "(n,seed uint8,flag bool) uint8 {var s uint8;for range n {for range n {if flag {s=seed} else {s=seed}}};return s}", "0")
		if r.Status != "counterexample" || input(t, r, "n") == 0 || r.Got == "0" || r.Got != r.Inputs["seed"] {
			t.Fatalf("the common assignment must replace the old state, got %+v", r)
		}
	})
	t.Run("retry an incomplete fold induction", func(t *testing.T) {
		// The output is constant. The graph proof only needs the word
		// bounds for s, even though its closed form is hard to infer.
		c := exampleContract(t, "(n uint8) uint8 {var s uint8;for range n {for range n {s=s*2+1}};return 0}", "0", nil)
		first := CheckWithSearch(context.Background(), c, 0, 20*time.Second, 0)
		if first.Status != "unproved" || first.Search != nil {
			t.Fatalf("unexpected result for a failed induction: %+v", first)
		}
		r := Check(context.Background(), c, 0, 20*time.Second)
		if r.Status != "proved" || r.Model != "control-flow" || r.Search == nil || !r.Search.Lexicographic || len(r.Search.Loops) != 2 {
			t.Fatalf("missing total correctness proof: %+v", r)
		}
	})
}
