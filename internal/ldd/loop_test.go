package ldd

import (
	"context"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// Translate each example under a freshly drafted signature. The expected
// result is supplied independently of the function body.
func exampleContract(t *testing.T, src, expect string, limits map[string]uint64) Contract {
	t.Helper()
	dir, err := os.MkdirTemp(".", "test-example-*")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(dir) })
	file := filepath.Join(dir, "f.go")
	if err := os.WriteFile(file, []byte("package p\nfunc F"+src), 0600); err != nil {
		t.Fatal(err)
	}
	c, err := Draft(file, "F")
	if err != nil {
		t.Fatal(err)
	}
	c.Expect, c.Max = expect, limits
	return c
}

func TestLoops(t *testing.T) {
	for _, tc := range []struct {
		loop   string
		limits map[string]uint64
	}{
		{"for i:=uint8(0); i<n; i++ {s+=i; s++}", nil},
		{"for i:=range n {s=s+i; s++}", map[string]uint64{"n": 17}},
		{"for i:=uint8(0); i<n; i++ {if i!=0{s+=i}; s++}", nil},
	} {
		c := exampleContract(t, "(n, seed uint8) uint8 {s:=seed; "+tc.loop+"; return s}", "seed", tc.limits)
		x, err := prepare(c)
		if err != nil {
			t.Fatalf("%s: %v", tc.loop, err)
		}
		if len(x.folds) != 1 || x.impl.op != "fold" || x.impl.args[0].op != "var" {
			t.Fatalf("%s was not lowered to one symbolic fold", tc.loop)
		}
		for _, n := range []int{0, 1, 2, 8, 16, 17, 128, 255} {
			if limit, ok := tc.limits["n"]; ok && uint64(n) > limit {
				continue
			}
			for _, seed := range []int{0, 1, 128, 255} {
				want := uint8(seed)
				for i := 0; i < n; i++ {
					want += uint8(i)
					want++
				}
				got := evaluate(x.impl, []*big.Int{big.NewInt(int64(n)), big.NewInt(int64(seed))})
				if got == nil || got.Uint64() != uint64(want) {
					t.Fatalf("%s at %d, %d: got %v want %d", tc.loop, n, seed, got, want)
				}
			}
		}
	}
	for _, tc := range []struct{ loop, bound string }{
		{"for i:=0;i<17;i++ {s++}", "17"},
		{"for range 1000 {s+=3}", "1000"},
		{"for range uint64(18446744073709551615) {s=s+s}", "18446744073709551615"},
	} {
		x, err := prepare(exampleContract(t, "(s uint32) uint32 {"+tc.loop+"; return s}", "s", nil))
		if err != nil {
			t.Fatalf("%s: %v", tc.loop, err)
		}
		if x.impl.op != "fold" || x.impl.args[0].value != tc.bound {
			t.Fatalf("lost constant bound %s", tc.bound)
		}
	}
}

func TestLoopState(t *testing.T) {
	x, err := prepare(exampleContract(t, `(n, a, b uint8, enabled bool) uint8 {
		for range n { b += a; if enabled {a++}; b += a }
		return b
	}`, "b", nil))
	if err != nil {
		t.Fatal(err)
	}
	// The mutable fields are sorted a,b even though b is assigned first.
	// Neither the loop limit nor the read-only flag belongs in the state.
	if len(x.folds) != 1 || len(x.impl.args) != 5 || x.impl.index != 1 ||
		x.impl.group != x.folds[0].group || x.impl.args[1].index != 1 || x.impl.args[2].index != 2 {
		t.Fatal("expected projections from one two-field state")
	}
	for _, enabled := range []int64{0, 1} {
		a, b := uint8(250), uint8(3)
		for range 23 {
			b += a
			if enabled == 1 {
				a++
			}
			b += a
		}
		got := evaluate(x.impl, []*big.Int{big.NewInt(23), big.NewInt(250), big.NewInt(3), big.NewInt(enabled)})
		if got == nil || got.Uint64() != uint64(b) {
			t.Fatalf("sequential updates with enabled=%d: got %v want %d", enabled, got, b)
		}
	}
}

func TestLoopSafetyWithoutWrites(t *testing.T) {
	x, err := prepare(exampleContract(t, `(n uint8, xs []bool) uint8 {
		for i:=range n { if xs[i] {} }
		var a uint8
		var b uint8
		for range n { a++; b+=a }
		return b
	}`, "0", nil))
	if err != nil {
		t.Fatal(err)
	}
	if len(x.folds) != 2 || len(x.safety) != 1 || x.safety[0].op != "allSteps" || x.safety[0].args[0] != x.folds[0] {
		t.Fatal("an unused loop result must not discard index safety checks")
	}
	if x.folds[0].group != 0 || x.folds[1].group != 1 || x.impl.group != 1 || x.impl.index != 1 {
		t.Fatal("each loop needs a distinct group shared by all its projections")
	}
}

func TestLoopBoundIsStable(t *testing.T) {
	for _, tc := range []struct {
		body   string
		limits map[string]uint64
	}{
		{"for i:=uint8(0);i<n;i++ {n++}", map[string]uint64{"n": 4}},
		{"for i:=uint8(0);i<n;i++ {i--}", map[string]uint64{"n": 4}},
		{"limit:=uint8(1); for i:=uint8(0);i<limit;i++ {limit++;s++}", nil},
		{"for range n {for range n {n++}}", nil},
		{"for i:=range n {for range i {i++}}", nil},
		{"for i:=0;i<3;i-- {s++}", nil},
		{"for i:=0;i<=3;i++ {s++}", nil},
		{"outer: for i:=0;i<3;i++ {if i==0{break outer};panic(1)}", nil},
		{"for range n {panic(1)}", map[string]uint64{"n": 0}},
		{"for range n {s++}", map[string]uint64{"n": 256}},
		{"for range n {s++}", map[string]uint64{"unknown": 4}},
		{"for range n {" + strings.Repeat("s=s+s;", 9) + "}", nil}, // one step exceeds the expression limit
	} {
		if _, err := prepare(exampleContract(t, "(n uint8) uint8 {var s uint8;"+tc.body+"; return s}", "0", tc.limits)); err == nil {
			t.Errorf("accepted %s with %v", tc.body, tc.limits)
		}
	}
}

func TestAdvancedContracts(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	for _, tc := range []struct {
		src, expect string
		limits      map[string]uint64
		status      string
	}{
		{"(xs []uint8) uint8 {var s uint8; for i:=0;i<len(xs);i++{s+=xs[i]};return s}", "wrap8(sum(xs))", map[string]uint64{"xs": 3}, "proved"},
		{"(xs []uint8) uint8 {var s uint8; for _,v:=range xs{s+=v};return s}", "sum(xs)", map[string]uint64{"xs": 2}, "counterexample"},
		{"(xs []bool, i uint8) bool {return int(i)<len(xs) && xs[i]}", "i<len(xs) && xs[i]", nil, "proved"},
		{"(xs []uint16) uint16 {if len(xs)==0{return 0}; return xs[len(xs)-1]}", "choose(len(xs)>0,xs[len(xs)-1],0)", nil, "proved"},
		{"(xs []uint8) bool {return len(xs)!=1 || xs[0]==xs[len(xs)-1]}", "true", nil, "proved"},
		{"() uint16 {var s uint16; for i:=0;i<3;i++ {s+=2};return s}", "6", nil, "proved"},
		{"(n uint8) uint8 {var s uint8;for range n {s+=3};return s}", "2*n", map[string]uint64{"n": 4}, "counterexample"},
		{"(n uint8) uint8 {if n==0{return 0}; return F(n-1)+3}", "2*n", map[string]uint64{"n": 4}, "counterexample"},
		{"(m map[uint8]uint8, k uint8) uint8 {if m[k]==0{return 1}; return m[k]}", "choose(has(m,k),m[k],1)", nil, "counterexample"},
		{"(s struct{N uint8}) uint8 {return s.N+1}", "s.N+1", nil, "counterexample"},
		{"(x uint8) uint8 {ch:=make(chan uint8); go func(){ch<-x+1}();return <-ch}", "x+1", nil, "counterexample"},
	} {
		c := exampleContract(t, tc.src, tc.expect, tc.limits)
		r := Check(context.Background(), c, 0, 20*time.Second)
		if r.Status != tc.status {
			t.Errorf("%s, wanted %s got %+v", tc.src, tc.status, r)
		}
	}
}

func TestUnsupportedIndexing(t *testing.T) {
	for _, src := range []string{
		"(n uint8) bool {return int(n+1)>int(n)}",
		"(xs []bool, n uint64) bool {return int(n)<len(xs) && xs[n]}",
		"(xs []bool) bool {xs[0]=true;return true}",
		"(xs []bool) bool {return xs[len(xs)+1]}",
		"(xs []bool) bool {return xs[0:1][0]}",
	} {
		if _, err := prepare(exampleContract(t, src, "true", nil)); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
}
