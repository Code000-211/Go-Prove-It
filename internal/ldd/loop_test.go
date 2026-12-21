package ldd

import (
	"context"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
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
		loop  string
		limit int
	}{
		{"for i:=uint8(0); i<n; i++ {s+=i; s++}", maxSteps},
		{"for i:=range n {s=s+i; s++}", maxSteps},
		{"for i:=uint8(0); i<n; i++ {if i!=0{s+=i}; s++}", 12},
	} {
		loop := tc.loop
		c := exampleContract(t, "(n, seed uint8) uint8 {s:=seed; "+loop+"; return s}", "seed", map[string]uint64{"n": uint64(tc.limit)})
		x, err := prepare(c)
		if err != nil {
			t.Fatalf("%s: %v", loop, err)
		}
		for n := 0; n <= tc.limit; n++ {
			for _, seed := range []int{0, 1, 128, 255} {
				want := uint8(seed)
				for i := 0; i < n; i++ {
					want += uint8(i)
					want++
				}
				got := evaluate(x.impl, []*big.Int{big.NewInt(int64(n)), big.NewInt(int64(seed))})
				if got.Uint64() != uint64(want) {
					t.Fatalf("%s at %d, %d: got %d want %d", loop, n, seed, got, want)
				}
			}
		}
	}
}

func TestLoopBoundIsStable(t *testing.T) {
	for _, tc := range []struct {
		body   string
		limits map[string]uint64
	}{
		{"for i:=uint8(0);i<n;i++ {s++}", nil},
		{"for i:=uint8(0);i<n;i++ {s++}", map[string]uint64{"n": 17}},
		{"for i:=uint8(0);i<n;i++ {n++}", map[string]uint64{"n": 4}},
		{"for i:=uint8(0);i<n;i++ {i--}", map[string]uint64{"n": 4}},
		{"limit:=uint8(1); for i:=uint8(0);i<limit;i++ {limit++;s++}", nil},
		{"for i:=0;i<17;i++ {s++}", nil},
		{"for i:=0;i<3;i-- {s++}", nil},
		{"for i:=0;i<=3;i++ {s++}", nil},
		{"for i:=0;i<3;i++ {if i==0{break};s++}", nil},
		{"for range n {panic(1)}", map[string]uint64{"n": 0}},
		{"for range n {s++}", map[string]uint64{"n": 256}},
		{"for range n {s++}", map[string]uint64{"unknown": 4}},
		{"for range n {s=s+s}", map[string]uint64{"n": 16}}, // exceeds the expanded expression limit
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
