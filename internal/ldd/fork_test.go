package ldd

import (
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"os"
	"path/filepath"
	"testing"
)

// Exercise both compiled Go and the model on the exact same function text.
func forkExample(x, y uint8) uint8 {
	a := make(chan uint8)
	b := make(chan uint8, 1)
	next := x + 1
	go func() { a <- next }()
	go func(p, q uint8) { b <- p - q }(y, x)
	diff := <-b
	return min(diff, <-a)
}

func forkFile(t *testing.T, src string) string {
	t.Helper()
	dir, err := os.MkdirTemp(".", "test-fork-*")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(dir) })
	file := filepath.Join(dir, "fork.go")
	if err := os.WriteFile(file, []byte("package sample\n"+src), 0600); err != nil {
		t.Fatal(err)
	}
	return file
}

func TestForkCompiled(t *testing.T) {
	src, err := os.ReadFile("fork_test.go")
	if err != nil {
		t.Fatal(err)
	}
	fs := token.NewFileSet()
	tree, err := parser.ParseFile(fs, "fork_test.go", src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	var file string
	for _, decl := range tree.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && fn.Name.Name == "forkExample" {
			file = forkFile(t, string(src[fs.Position(fn.Pos()).Offset:fs.Position(fn.End()).Offset]))
		}
	}
	c, err := Draft(file, "forkExample")
	if err != nil {
		t.Fatal(err)
	}
	c.Expect = "min(choose(x == 255, 0, x + 1), choose(y < x, y + 256 - x, y - x))"
	target, err := prepare(c)
	if err != nil {
		t.Fatal(err)
	}
	for _, x := range []uint8{0, 1, 23, 254, 255} {
		for _, y := range []uint8{0, 1, 23, 254, 255} {
			args := []*big.Int{big.NewInt(int64(x)), big.NewInt(int64(y))}
			want := int64(forkExample(x, y))
			got, spec := evaluate(target.impl, args).Int64(), evaluate(target.spec, args).Int64()
			if got != want || spec != want {
				t.Fatalf("forkExample(%d,%d) = %d, model = %d, spec = %d", x, y, want, got, spec)
			}
		}
	}
}

func TestForkJoins(t *testing.T) {
	for _, tc := range []struct {
		body string
		want bool
	}{
		{"ch := make(chan uint8); go func(){ch <- 255}(); return <-ch + n == 0", true},
		{"ch := make(chan bool, 0); go func(){ch <- n > 0}(); return <-ch", true},
		{"ch := make(chan bool); go func(){ch <- n > 0}(); return !((<-ch) && n > 0)", false},
		{"a := make(chan uint8); b := make(chan uint8); go func(){a <- n}(); go func(){b <- n}(); return <-a + <-b == 2", true},
	} {
		c := Contract{File: forkFile(t, "func F(n uint8) bool {"+tc.body+"}"), Package: "sample", Signature: "F(n uint8) bool", Expect: "true"}
		target, err := prepare(c)
		if err != nil {
			t.Fatalf("%s: %v", tc.body, err)
		}
		if got := evaluate(target.impl, []*big.Int{big.NewInt(1)}).Sign() != 0; got != tc.want {
			t.Errorf("%s: unexpected output %t", tc.body, got)
		}
	}
}

func TestRejectUnsafeForks(t *testing.T) {
	for _, op := range []string{"&&", "||"} {
		body := "ch := make(chan bool); go func(){ch <- n}(); return n " + op + " <-ch"
		c := Contract{File: forkFile(t, "func F(n bool) bool {"+body+"}"), Package: "sample", Signature: "F(n bool) bool", Expect: "n"}
		if _, err := prepare(c); err == nil {
			t.Fatal("accepted conditional receive", body)
		}
	}
	const makeCh = "ch := make(chan uint8); "
	const spawn = "go func() { ch <- n }(); "
	const join = "return <-ch"
	for name, body := range map[string]string{
		"missing join":          makeCh + spawn + "return n",
		"missing worker":        makeCh + join,
		"receive before launch": makeCh + "v := <-ch; " + spawn + "return v",
		"conditional join":      makeCh + spawn + "if n > 2 {return <-ch}; return n",
		"alias":                 makeCh + "alias := ch; " + spawn + "return <-alias",
		"multiple producers":    makeCh + spawn + spawn + join,
		"multiple receives":     makeCh + spawn + "return <-ch + <-ch",
		"multiple sends":        makeCh + "go func(){ch <- n; ch <- n}(); " + join,
		"worker dependency":     makeCh + "other := make(chan uint8); go func(){ch <- <-other}(); go func(){other <- <-ch}(); " + join,
		"parent send":           makeCh + spawn + "ch <- n; " + join,
		"close":                 makeCh + spawn + "close(ch); " + join,
		"capture mutation":      makeCh + spawn + "n++; " + join,
		"worker mutation":       makeCh + "go func(){n++; ch <- n}(); " + join,
		"worker shadowing":      makeCh + "go func(n uint8){ch <- n}(n); " + join,
		"worker division":       makeCh + "go func(){ch <- n/n}(); " + join,
		"worker recursion":      makeCh + "go func(){ch <- F(n)}(); " + join,
		"argument effects":      makeCh + "go func(p uint8){ch <- n}(n/n); " + join,
		"dynamic capacity":      "ch := make(chan uint8, n); " + spawn + join,
		"shared memory":         makeCh + "p := &n; go func(){ch <- *p}(); " + join,
		"lost worker":           makeCh + "go func(){for {}}(); " + spawn + join,
	} {
		t.Run(name, func(t *testing.T) {
			c := Contract{File: forkFile(t, "func F(n uint8) uint8 {"+body+"}"), Package: "sample", Signature: "F(n uint8) uint8", Expect: "n"}
			if _, err := prepare(c); err == nil {
				t.Fatal("accepted", body)
			}
		})
	}
}
