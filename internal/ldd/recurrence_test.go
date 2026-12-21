package ldd

import (
	"context"
	"fmt"
	"os/exec"
	"strconv"
	"strings"
	"testing"
	"time"
)

const countStepsSrc = "(n uint64) uint64 { var s uint64; for range n { s++ }; return s }"

func TestRecurrenceProofSize(t *testing.T) {
	c := exampleContract(t, countStepsSrc, "n", nil)
	proof := func(limit uint64) string {
		t.Helper()
		c.Max = map[string]uint64{"n": limit}
		src, err := Proof(c, 0)
		if err != nil {
			t.Fatal(err)
		}
		return src
	}
	small, large := proof(17), proof(1_000_000)
	if !strings.Contains(large, "1000000") || strings.ReplaceAll(large, "1000000", "17") != small {
		t.Fatal("only the limit should change when the loop count grows")
	}
}

func TestRecurrenceInduction(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	const addTwo = "(n, seed uint32) uint32 { if n == 0 { return seed }; return F(n-1, seed) + 2 }"
	cases := []struct {
		src, expect string
		limits      map[string]uint64
	}{
		{countStepsSrc, "n", nil},
		{addTwo, "wrap32(seed+2*n)", nil},
		{addTwo, "seed+2*n", map[string]uint64{"n": 1_000_000, "seed": 100}},
		{"() uint64 { var s uint64; for range 1000 { s += 3 }; return s }", "3000", nil},
		{"() uint64 { var s uint64; for range uint64(18446744073709551615) { s++ }; return s }", "18446744073709551615", nil},
		{"(n uint32) uint32 { var a uint32; var b uint32; for range n { a++; b += 2 }; return a+b }", "wrap32(3*n)", nil},
		{"(n uint32, flag bool) bool { if n == 0 { return flag }; return F(n-1, flag) && n <= 10 }", "flag && n <= 10", nil},
		{"(n uint32) uint32 { var s uint32; for i := range n { if i < 100 { s++ } }; return s }", "min(n,100)", nil},
		{"(xs []uint16, seed uint16) uint16 { s := seed; for _, v := range xs { s += v }; return s }", "wrap16(seed+sum(xs))", nil},
		{"(n uint16, xs []bool) uint16 { var s uint16; for i := range n { if int(i) < len(xs) && xs[i] {}; s++ }; return s }", "n", nil},
	}
	var batch strings.Builder
	for i, tc := range cases {
		src, err := Proof(exampleContract(t, tc.src, tc.expect, tc.limits), i)
		if err != nil {
			t.Fatalf("%s: %v", tc.src, err)
		}
		if strings.Count(src, "induction ") != 1 {
			t.Errorf("expected a single induction proof for %s", tc.src)
		}
		batch.WriteString(src)
	}
	log, err := runLean(context.Background(), "gpi0", batch.String(), 45*time.Second)
	if err != nil {
		t.Errorf("Lean: %v\n%.2000s", err, log)
	}
	for i, tc := range cases {
		if !acknowledged(fmt.Sprintf("gpi%d", i), log) {
			t.Errorf("missing valid proof for %s", tc.src)
		}
	}
}

func TestRecurrenceCounterexamples(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	t.Run("full-width overflow", func(t *testing.T) {
		for _, src := range []string{
			"(n uint32) uint32 {var s uint32;for range n{s+=2};return s}",
			"(n uint32) uint32 {if n==0{return 0};return F(n-1)+2}",
		} {
			c := exampleContract(t, src, "2*n", nil)
			r := Check(context.Background(), c, 0, 20*time.Second)
			n, err := strconv.ParseUint(r.Inputs["n"], 10, 32)
			if r.Status != "counterexample" || err != nil || n < 1<<31 || r.Got != fmt.Sprint(uint32(2*n)) || r.Want != fmt.Sprint(2*n) {
				t.Fatalf("expected a kernel-confirmed uint32 overflow, got %+v", r)
			}
		}
	})
	t.Run("skipped iteration", func(t *testing.T) {
		c := exampleContract(t, "(n uint32) uint32 { var s uint32; for i := range n { if i != 17 { s++ } }; return s }", "n", nil)
		r := Check(context.Background(), c, 0, 20*time.Second)
		n, err := strconv.ParseUint(r.Inputs["n"], 10, 32)
		if r.Status != "counterexample" || err != nil || n <= 17 || r.Got != strconv.FormatUint(n-1, 10) || r.Want != r.Inputs["n"] {
			t.Fatalf("expected a confirmed witness beyond iteration 17, got %+v", r)
		}
	})
	// The empty branch still evaluates its condition and can panic.
	t.Run("missing index guard", func(t *testing.T) {
		c := exampleContract(t, "(n uint16, xs []bool) uint16 { var s uint16; for i := range n { if xs[i] {}; s++ }; return s }", "n", nil)
		r := Check(context.Background(), c, 0, 20*time.Second)
		n, err := strconv.ParseUint(r.Inputs["n"], 10, 16)
		length, lengthErr := strconv.ParseUint(r.Inputs["len(xs)"], 10, 64)
		if r.Status != "counterexample" || err != nil || lengthErr != nil || n <= length || r.Got != panicResult || r.Want != r.Inputs["n"] {
			t.Fatalf("expected an out-of-bounds witness, got %+v", r)
		}
	})
}
