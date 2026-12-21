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

func TestControlExecution(t *testing.T) {
	// Compare the interpreted transitions with Go, including a return
	// that bypasses updates in both the inner and outer loop.
	c := exampleContract(t, `(n, m, seed uint8, stop bool) uint8 {
		s:=seed
		for i:=range n {
			if i==1 {continue}
			for j:=range m {
				if j==3 {break}
				if j==1 {continue}
				if stop && i==2 && j==2 {return s+i}
				s+=i*j+1
			}
			s+=2
			if i==4 {break}
			s++
		}
		return s+9
	}`, "0", nil)
	x, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	native := func(n, m, s uint8, stop bool) uint8 {
		for i := range n {
			if i == 1 {
				continue
			}
			for j := range m {
				if j == 3 {
					break
				}
				if j == 1 {
					continue
				}
				if stop && i == 2 && j == 2 {
					return s + i
				}
				s += i*j + 1
			}
			s += 2
			if i == 4 {
				break
			}
			s++
		}
		return s + 9
	}
	for n := range uint8(7) {
		for m := range uint8(6) {
			for _, seed := range []uint8{0, 242, 255} {
				for _, stop := range []bool{false, true} {
					args := []*big.Int{big.NewInt(int64(n)), big.NewInt(int64(m)), big.NewInt(int64(seed)), truthValue(stop)}
					want, got := native(n, m, seed, stop), evaluate(x.impl, args)
					if got == nil || got.Uint64() != uint64(want) {
						t.Fatalf("F(%d,%d,%d,%t) = %v, want %d", n, m, seed, stop, got, want)
					}
				}
			}
		}
	}
}

func TestControlInduction(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	cases := []struct{ src, expect string }{
		{"(n,limit uint32) uint32 {var s uint32;for i:=range n {s++;if i>=limit {break}};return s}", "min(n,limit+1)"},
		{"(n uint32) uint32 {var s uint32;for range n {if s==10{break};s++};return s}", "min(n,10)"},
		{"(n uint32) uint32 {var s uint32;for i:=range n {if i<2{continue};if i>=10{break};s++};return s}", "min(n,10)-2"},
		{"(n uint32) uint32 {var s uint32;for i:=range n {if i==5{return 7};if i==10{break};s++};return s}", "choose(n>5,7,n)"},
		{"(n,m uint32) uint32 {var s uint32;for range n {for j:=range m {if j>=5{break};if j%2==0{continue};s++}};return s}", "wrap32(n*(min(m,5)/2))"},
		{"(n,m uint8) uint8 {var s uint8;for i:=range n {for j:=range m {if j==1{return i+3};s++};s++};return s}", "choose(n>0&&m>1,3,wrap8(n*(m+1)))"},
		{"(n uint8,xs []uint8) uint8 {for i:=range n {if i==0{return 1};if xs[i]>0{}};return 0}", "choose(n>0,1,0)"},
		{"(n uint8,xs []uint8) uint8 {for i:=range n {if i==0{continue};if i>0{break};if xs[i]>0{}};return 0}", "0"},
		{"(xs []uint8) uint8 {for range xs {return xs[0]};return 0}", "choose(len(xs)>0,xs[0],0)"},
		{"(xs []uint8,key uint8) uint8 {var s uint8;for _,v:=range xs {if v==key{return s};s++};return s}", "wrap8(indexOf(xs,key))"},
		{"(xs []bool) bool {for _,b:=range xs {if b{return true}};return false}", "contains(xs,true)"},
		{"(n uint32) uint32 {var s uint32;for i:=range n {s+=(i+1)*(i+1)*(i+1)};return s}", "wrap32(sumCubes(n))"},
		{"(n uint32) uint32 {if n==0{return 1};return n*F(n-1)}", "wrap32(factorial(n))"},
		{"(n,m uint32) uint32 {var s uint32;for i:=range n {for j:=range m{s+=i*j}};return s}", "wrap32(triangle(n-1)*triangle(m-1))"},
		{"(n uint32) uint32 {var s uint32;for i:=range n {s+=i*(i+1)};return s}", "wrap32(sumSquares(n-1)+triangle(n-1))"},
	}
	var batch strings.Builder
	for i, tc := range cases {
		proof, err := Proof(exampleContract(t, tc.src, tc.expect, nil), i)
		if err != nil {
			t.Fatalf("%s: %v", tc.src, err)
		}
		if !strings.Contains(proof, "induction _k with") {
			t.Fatalf("missing recurrence induction for %s", tc.src)
		}
		batch.WriteString(proof)
	}
	log, err := runLean(context.Background(), "gpi0", batch.String(), 120*time.Second)
	if err != nil {
		t.Errorf("Lean: %v\n%.1400s", err, log)
	}
	for i, tc := range cases {
		if !acknowledged(fmt.Sprintf("gpi%d", i), log) {
			t.Errorf("missing valid proof for %s", tc.src)
		}
	}
}

func TestControlCounterexamples(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("install Lean for this test")
	}
	for _, jump := range []string{"break", "continue", "return 7"} {
		t.Run(jump, func(t *testing.T) {
			c := exampleContract(t, "(n uint8) uint8 {var s uint8;for i:=range n {if i==17{"+jump+"};s++};return s}", "n", nil)
			r := Check(context.Background(), c, 0, 20*time.Second)
			n, err := strconv.Atoi(r.Inputs["n"])
			expected := map[string]int{"break": 17, "continue": n - 1, "return 7": 7}
			if err != nil || n <= 17 || r.Status != "counterexample" || r.Got != strconv.Itoa(expected[jump]) || r.Want != r.Inputs["n"] {
				t.Fatalf("expected the changed iteration to be observed, got %+v", r)
			}
		})
	}
	for _, tc := range []struct{ name, src, expect, got string }{
		{"read before break", "(n uint8,xs []uint8) uint8 {for i:=range n {if i>0{break};if xs[i]==0{continue}};return 0}", "0", panicResult},
		{"return operand", "(n uint8,xs []uint8) uint8 {for i:=range n {if i==0{return xs[0]}};return 0}", "0", panicResult},
		{"wrong membership", "(xs []uint8,k uint8) bool {for _,v:=range xs {if v==k{return false}};return true}", "contains(xs,k)", ""},
		{"missing wrap", "(n uint8) uint8 {var s uint8;for i:=range n {s+=i*i};return s}", "sumSquares(n-1)", ""},
		{"nonlinear overflow", "(n,x uint8) uint8 {p:=uint8(1);for range n {p*=x};return p}", "pow(x,n)", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := Check(context.Background(), exampleContract(t, tc.src, tc.expect, nil), 0, 20*time.Second)
			if r.Status != "counterexample" || r.Got == r.Want || tc.got != "" && r.Got != tc.got {
				t.Fatalf("expected a verified mismatch, got %+v", r)
			}
		})
	}
}

func TestControlRejectsUnsafeSyntax(t *testing.T) {
	for _, body := range []string{
		"for range n {continue;panic(0)}", "for range n {break; n++}",
		"for range n {return 1;panic(0)}", "for range n {s+=n%s}",
	} {
		c := exampleContract(t, "(n uint8) uint8 {var s uint8;"+body+";return s}", "0", nil)
		if _, err := prepare(c); err == nil {
			t.Errorf("accepted %q", body)
		}
	}
	for _, expect := range []string{"sumSquares(true)", "pow(n,true)", "factorial(false)", "contains(n,0)", "indexOf(n,n)", "n/0", "n%n"} {
		if _, err := prepare(exampleContract(t, "(n uint8) uint8 {return n}", expect, nil)); err == nil {
			t.Errorf("accepted %s", expect)
		}
	}
}
