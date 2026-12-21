package ldd

import (
	"context"
	"os/exec"
	"strings"
	"testing"
	"time"
)

func TestSearchPreservesContract(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	c := exampleContract(t, "(xs []uint8, a, b uint8) uint8 {for a>0||b>0{if b!=0{b--}else{a--}};if len(xs)>0{return xs[0]};return a+b}", "choose(len(xs)>0,xs[0],0)", map[string]uint64{"a": 200})
	c.Loops = []LoopHint{{At: "#1", Invariant: "true"}}
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	before := x.proof(2)
	r := Result{Contract: c}
	after := x.check(context.Background(), &r, 2, 20*time.Second, 1)
	if r.Status != "proved" || r.Search == nil || r.Search.Attempts != 1 || len(r.Search.Loops) != 1 || r.Search.Loops[0].Decreases != "(a + b)" || r.Search.Loops[0].Invariant != "true" {
		t.Fatalf("missing check for supplied invariant and inferred measure: %+v", r)
	}
	if x.proof(2) != before || len(x.names) != 3 || len(x.sequences["xs"].samples) != 0 || c.Loops[0].Decreases != "" {
		t.Fatal("proof search changed the original target")
	}
	// The witness pass tries concrete slices. These must not leak into
	// the proof, even for an indexed read in the expectation.
	prefix := func(p string) string { s, _, _ := strings.Cut(p, "def gpi2_inv"); return s }
	statement := func(p string) string {
		_, s, _ := strings.Cut(p, "theorem gpi2 ")
		s, _, _ = strings.Cut(s, ":= by")
		return s
	}
	if before == after || prefix(before) != prefix(after) || statement(before) != statement(after) || !strings.Contains(statement(after), "∀ j, _xs0 j < 2 ^ 8") || !strings.Contains(statement(after), "x1 ≤ 200") {
		t.Fatalf("changed program or theorem: %s", statement(after))
	}
}

func TestSearchRejectsSampleOnlyCertificate(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	// The short prefixes all decrease, but the transition at 213 stalls.
	// Exercise search directly to bypass the earlier cycle detector.
	c := exampleContract(t, "(n uint16) uint16 {for n>1 {if n!=213 {n/=2}};return n}", "min(n,1)", nil)
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	r := Result{Contract: c, Status: "unproved"}
	p := x.search(context.Background(), &r, 0, 20*time.Second, 1, x.proof(0))
	if p != "" || r.Search == nil || r.Search.Attempts != 1 || len(r.Search.Loops) > 0 {
		t.Fatalf("unverified certificate or exceeded budget: %+v", r.Search)
	}
	if got := Check(context.Background(), c, 0, 20*time.Second); got.Status != "counterexample" || got.Got != cycleResult || got.Search != nil {
		t.Fatalf("expected a verified cycle before proof search: %+v", got)
	}
}

func TestSearchKeepsExplicitMeasures(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	c := exampleContract(t, "(n uint32) uint32 {for n>1 {n/=2};return n}", "min(n,1)", nil)
	c.Loops = []LoopHint{{At: "#1", Decreases: "0"}}
	bad := CheckWithSearch(context.Background(), c, 1, 20*time.Second, 1)
	if bad.Status != "unproved" || bad.Search == nil || bad.Search.Attempts != 1 || len(bad.Search.Loops) != 0 {
		t.Fatalf("bad explicit measure was replaced: %+v", bad)
	}
	c.Loops[0].Decreases = "n"
	good := Check(context.Background(), c, 1, 20*time.Second)
	if good.Status != "proved" || good.Search == nil || len(good.Search.Loops) != 1 || good.Search.Loops[0].Decreases != "n" || !strings.Contains(good.Search.Loops[0].Invariant, "min(n, 1)") {
		t.Fatalf("missing checked invariant: %+v", good)
	}
}

func TestSearchSkipsUnavailableLean(t *testing.T) {
	c := exampleContract(t, "(n uint32) uint32 {for n>1 {n/=2};return n}", "min(n,1)", nil)
	for _, tc := range []string{"cancelled", "missing", "timeout"} {
		t.Run(tc, func(t *testing.T) {
			ctx, cancel := context.WithCancel(context.Background())
			defer cancel()
			timeout := 20 * time.Second
			switch tc {
			case "cancelled":
				cancel()
			case "missing":
				t.Setenv("PATH", t.TempDir())
			case "timeout":
				timeout = time.Nanosecond
			}
			r := Check(ctx, c, 0, timeout)
			if r.Status != "unproved" || r.Search != nil {
				t.Fatalf("retried failed invocation: %+v", r)
			}
		})
	}
}
