package ldd

import (
	"context"
	"fmt"
	"math/big"
	"os/exec"
	"strings"
	"testing"
	"time"
)

func TestFlowExecution(t *testing.T) {
	// Compare a compiled function with a separate lowering of the same body.
	c := exampleContract(t, `(rows, cols, seed uint8, skip bool) uint8 {
		s:=seed
	Outer:
		for i:=uint8(0);i<rows;i++{
			var j uint8
			for j<cols{
				j++
				if j==1 && skip{continue Outer}
				if j==4 && i==2{break Outer}
				if i==3 {goto Finish}
				s+=j*i+1
			}
			s++
		}
		s+=2
	Finish:
		if seed>0 {seed--; s+=3;goto Finish}
		return s
	}`, "0", nil)
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	native := func(rows, cols, seed uint8, skip bool) uint8 {
		s := seed
	Outer:
		for i := uint8(0); i < rows; i++ {
			var j uint8
			for j < cols {
				j++
				if j == 1 && skip {
					continue Outer
				}
				if j == 4 && i == 2 {
					break Outer
				}
				if i == 3 {
					goto Finish
				}
				s += j*i + 1
			}
			s++
		}
		s += 2
	Finish:
		if seed > 0 {
			seed--
			s += 3
			goto Finish
		}
		return s
	}
	for i := range uint8(7) {
		for j := range uint8(6) {
			for _, seed := range []uint8{0, 7, 254} {
				for _, skip := range []bool{false, true} {
					d := diagnostic{args: []*big.Int{big.NewInt(int64(i)), big.NewInt(int64(j)), big.NewInt(int64(seed)), truthValue(skip)}, left: maxDiagnosticOps}
					got, _ := d.execute(x.flow)
					want := fmt.Sprint(native(i, j, seed, skip))
					if got != want {
						t.Fatalf("rows=%d cols=%d seed=%d skip=%t: got %s want %s", i, j, seed, skip, got, want)
					}
				}
			}
		}
	}
}

func TestFlowProofs(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	cases := []struct{ src, expect string }{
		{"(n uint64) uint64 {var i uint64; for {if i==n{return i};i++}}", "n"},
		{"(n uint32) uint32 {var s uint32;Again:if n==0{goto Done};n--;s+=2;goto Again;Done:return s}", "wrap32(n*2)"},
		{"(n uint32) uint32 {var i uint32;for i<n{if i>5{goto Out};i++};Out:return i}", "min(n,6)"},
		{"(n uint8, xs []uint8) uint8 {for n>0 {if len(xs)==0{goto Out};return xs[0]}; Out:return 0}", "choose(n>0&&len(xs)>0,xs[0],0)"},
		{"(n, m uint8) uint8 {var s uint8; Outer: for range n{for j:=range m {if j==0 {continue Outer}};s++};return s}", "choose(m==0,n,0)"},
		{"(n uint32) uint32 {var s uint32;for i:=range n {s+=i*i*i*i+i*i};return s}", "wrap32(sumPowers(n-1,4)+sumSquares(n-1))"},
		{"(n, seed uint32) uint32 {s:=seed;for range n{s=s*s*s};return s}", "wrap32(pow(seed,pow(3,n)))"},
		{"(n uint32) uint32 {var i uint32;var s uint32;for i<n {i++;s+=i*i*i*i};return s}", "wrap32(sumPowers(n,4))"},
		{"(n uint32) uint32 {var i uint32;var s uint32;for i<n {s+=i*i*i*i;i++};return s}", "wrap32(sumPowers(n-1,4))"},
		{"(n uint8) uint8 {goto End; Dead:goto Dead; End:return n}", "n"},
		{"(n uint8) uint8 {var s uint8;outer: for i:=0;i<3;i++ {if i==0{break outer};s++};return s}", "0"},
	}
	var out strings.Builder
	for i, tc := range cases {
		p, err := Proof(exampleContract(t, tc.src, tc.expect, nil), i)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(p, "_State where") && (!strings.Contains(p, "strongRecOn") || !strings.Contains(p, "∃ k,")) {
			t.Fatal("missing total correctness proof")
		}
		out.WriteString(p)
	}
	log, err := runLean(context.Background(), "gpi0", out.String(), 120*time.Second)
	if err != nil {
		t.Fatalf("flow replay: %v\n%.1400s", err, log)
	}
	for i, tc := range cases {
		if !acknowledged(fmt.Sprintf("gpi%d", i), log) {
			t.Fatalf("unverified proof for %s", tc.src)
		}
	}
}

func TestFlowCounterexamples(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	for _, tc := range []struct{ name, src, expect, got string }{
		{"stalled continue", "(n uint8) uint8 {var i uint8;for i<n{if i==17{continue};i++};return i}", "n", cycleResult},
		{"goto cycle", "() uint8 {L:goto L}", "42", cycleResult},
		{"overflow loop", "(n uint8) uint8 {var i uint8;for i<=n{i++};return 0}", "0", cycleResult},
		{"read before goto", "(xs []uint8) uint8 {if xs[0]==0{goto Out};return 0;Out:return 0}", "0", panicResult},
		{"zero divisor", "(n uint8) uint8 {for n>0{n%=n-n};return 0}", "0", panicResult},
		{"early goto", "(n uint8) uint8 {var i uint8;for i<n{if i==17{goto Done};i++};Done:return i}", "n", "17"},
		{"wrong recurrence", "(n, a uint8) uint8 {s:=a;for range n{s=s*s+2};return s}", "term(n,0)", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := exampleContract(t, tc.src, tc.expect, nil)
			if tc.name == "wrong recurrence" {
				c.Recurrence = &Recurrence{Base: []string{"a"}, Step: []string{"wrap8(prev(0)*prev(0)+1)"}}
			}
			r := Check(context.Background(), c, 0, 20*time.Second)
			if r.Status != "counterexample" || r.Search != nil || r.Got == r.Want || tc.got != "" && r.Got != tc.got {
				t.Fatalf("expected a verified mismatch, got %+v", r)
			}
			if tc.got == cycleResult && (r.Cycle == nil || r.Cycle.Period <= 0) {
				t.Fatalf("expected a positive period, got %+v", r)
			}
			if tc.name == "overflow loop" && (r.Inputs["n"] != "255" || r.Cycle.Period != 256) {
				t.Fatalf("wrong cycle: %+v", r)
			}
		})
	}
}

func TestFlowHintsAreObligations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	c := exampleContract(t, "(n uint8) uint8 {var i uint8;for i<n{i++};return i}", "n", nil)
	for _, hint := range []LoopHint{
		{At: "#1", Invariant: "false"},
		{At: "#1", Invariant: "i == 0"},
		{At: "#1", Decreases: "0"},
		{At: "#1", Decreases: "i"},
	} {
		c.Loops = []LoopHint{hint}
		r := Check(context.Background(), c, 0, 20*time.Second)
		if r.Status != "unproved" {
			t.Fatalf("bad certificate accepted: %+v", r)
		}
	}
}

func TestFlowRejectsInvalidContracts(t *testing.T) {
	src := "(n uint8) uint8 {var i uint8;for i<n{i++};return i}"
	c := exampleContract(t, src, "n", nil)
	for _, hint := range []LoopHint{
		{At: "#2", Decreases: "n"},
		{At: "#1", Invariant: "i+1"},
		{At: "#1", Decreases: "i<n"},
		{At: "#1", Invariant: "i<n // sorry"},
		{At: "#1", Invariant: "old(i)==0"},
		{At: "#1", Invariant: "i == 0; sorry"},
	} {
		c.Loops = []LoopHint{hint}
		if _, err := prepare(c); err == nil {
			t.Errorf("accepted %+v", hint)
		}
	}
	c.Loops = nil
	for _, expect := range []string{"sumPowers(n,0)", "sumPowers(n,n)", "sumPowers(sumSquares(n),2)", "term(n,0)", "counter()", "gcd(n,true)"} {
		bad := c
		bad.Expect = expect
		if _, err := prepare(bad); err == nil {
			t.Errorf("accepted %q", expect)
		}
	}
	for _, step := range []string{"prev(1)", "prev(-1)", "term(n,0)", "index()==0", "prev(0) // ignored", "prev(0)/0", "prev(0)+i"} {
		c.Recurrence = &Recurrence{Base: []string{"1"}, Step: []string{step}}
		if _, err := prepare(c); err == nil {
			t.Errorf("accepted recurrence %s", step)
		}
	}
	for _, s := range []string{
		"goto L; x:=n; L:return x",
		"L:for n>0{break Missing};return 0",
		"L:for n>0{n:=n-1;if n==0{break L}};return n",
		"for n>0{goto Done;panic(0)};Done:return 0",
	} {
		if _, err := prepare(exampleContract(t, "(n uint8) uint8 {"+s+"}", "n", nil)); err == nil {
			t.Errorf("accepted %s", s)
		}
	}
}

func TestFlowBudgetAndIntDomain(t *testing.T) {
	c := exampleContract(t, "(n uint32) uint32 {var i uint32;for i<n {i++};return i}", "n", nil)
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	d := diagnostic{args: []*big.Int{big.NewInt(50000)}, left: 30}
	if result, _ := d.execute(x.flow); result != "" {
		t.Fatalf("a search cutoff became %q", result)
	}
	c = exampleContract(t, "(n uint8) uint8 {i:=0;for i==0 {i--};return n}", "n", nil)
	x, err = prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	d = diagnostic{args: []*big.Int{big.NewInt(2)}, left: 100}
	if result, _ := d.execute(x.flow); result != "" {
		t.Fatalf("negative int outside the model became %q", result)
	}
}

func TestGotoRestartsInitializer(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	c := exampleContract(t, `(n uint8) uint8 {
		var visits uint8
	Restart:
		for i:=uint8(0);i<2;i++{
			if visits<n && i==0 {visits++;goto Restart}
		}
		return visits
	}`, "n", nil)
	c.Loops = []LoopHint{
		{At: "#1", Invariant: "visits <= n", Decreases: "3*(n-visits)+3"},
		{At: "#2", Invariant: "visits <= n && (i == 0 || visits == n) && i <= 2", Decreases: "3*(n-visits)+(2-i)"},
	}
	r := Check(context.Background(), c, 0, 20*time.Second)
	if r.Status != "proved" || r.Model != "control-flow" {
		t.Fatalf("expected a verified restart, got %+v", r)
	}
}

func TestRejectFalseCycle(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	c := exampleContract(t, "(n uint8) uint8 {for n!=0{n--};return 0}", "0", nil)
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	x.flow.witness = traceLength{steps: 0, period: 1}
	log, err := runLean(context.Background(), "witness", x.refutation([]string{"2"}, cycleResult, "0"), 20*time.Second)
	if err == nil || !strings.Contains(log, "decide") {
		t.Fatalf("expected Lean to reject a fabricated cycle, got %v %.240s", err, log)
	}
}

func TestCountdownRecurrence(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	c := exampleContract(t, "(n, seed uint16) uint16 {v:=seed;for n!=0{v=v*v+3;n--};return v}", "term(n,0)", nil)
	c.Recurrence = &Recurrence{Base: []string{"seed"}, Step: []string{"wrap16(prev(0)*prev(0)+3)"}}
	r := Check(context.Background(), c, 0, 20*time.Second)
	if r.Status != "proved" {
		t.Fatalf("expected a nonlinear countdown proof, got %+v", r)
	}
}
