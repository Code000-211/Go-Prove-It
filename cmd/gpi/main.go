// Command gpi checks selected Go functions against independent mathematical contracts.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"go/build"
	"io"
	"os"
	"os/exec"
	"strings"
	"time"

	"github.com/Code000-211/Go-Prove-It/internal/ldd"
)

const usage = `Usage:
  gpi init FILE.go FUNCTION   create gpi.json with an empty expectation
  gpi add FILE.go FUNCTION    append another target
  gpi check [-json] [-spec FILE] [-sha256 HEX] [-timeout 20s] [-search 4]
  gpi lean [-spec FILE] [-sha256 HEX] [-timeout 20s] [-search 4]    export Lean proofs

Run from the project root. Only proved contracts pass. Run go test separately.
An optional "max" object sets inclusive limits on unsigned inputs or slice lengths.
For example, "max": {"items": 8} restricts the proof to that input domain.
Set -search to 0 through 8. Zero disables automatic loop proof retries.
Optional "loops" entries propose invariants and decreasing measures for Lean.
A "recurrence" defines independent base and step expressions for term(n, i).`

type report struct {
	Digest  string       `json:"spec_sha256,omitempty"`
	Results []ldd.Result `json:"results"`
	Error   string       `json:"error,omitempty"`
}

func printResult(w io.Writer, r ldd.Result) {
	fmt.Fprintf(w, "%s  %s:%d  %s\n", r.Status, r.File, r.Line, r.Signature)
	if r.Model != "" {
		fmt.Fprintln(w, "  model", r.Model)
	}
	if len(r.Max) != 0 {
		limits, _ := json.Marshal(r.Max) // string keys and uint64 values only
		fmt.Fprintf(w, "  max %s\n", limits)
	}
	if s := r.Search; s != nil {
		fmt.Fprintf(w, "  search attempts %d\n", s.Attempts)
		if s.Lexicographic {
			fmt.Fprintln(w, "  local measures combined in lexicographic order")
		}
		for _, h := range s.Loops {
			fmt.Fprintf(w, "  %s invariant %s, decreases %s\n", h.At, h.Invariant, h.Decreases)
		}
	}
	if r.Detail != "" {
		fmt.Fprintln(w, " ", r.Detail)
	}
	if r.Cycle != nil {
		fmt.Fprintf(w, "  repeated state after %d transitions, period %d\n", r.Cycle.Start, r.Cycle.Period)
	}
	if r.Got != "" {
		fmt.Fprintf(w, "  inputs %v, got %s, expected %s\n", r.Inputs, r.Got, r.Want)
	}
}

// go/build cannot reproduce overlays or arbitrary go command flags. Never
// silently verify the default file when the build uses a different variant.
func checkBuild() error {
	cmd := exec.Command("go", "env", "-json", "GOFLAGS", "GOOS", "GOARCH", "CGO_ENABLED")
	cmd.Env = append(os.Environ(), "GOTOOLCHAIN=local")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("go env: %w", err)
	}
	var env map[string]string
	if err := json.Unmarshal(out, &env); err != nil {
		return err
	}
	for _, flag := range []string{"-tags", "-overlay", "-race", "-msan", "-asan", "-compiler"} {
		if strings.Contains(env["GOFLAGS"], flag) {
			return fmt.Errorf("unsupported build configuration: GOFLAGS contains %s", flag)
		}
	}
	if env["GOOS"] != build.Default.GOOS || env["GOARCH"] != build.Default.GOARCH || (env["CGO_ENABLED"] == "1") != build.Default.CgoEnabled {
		return fmt.Errorf("go env differs from go/build, set GOOS, GOARCH and CGO_ENABLED explicitly")
	}
	return nil
}

func main() { os.Exit(run(os.Args[1:])) }
func run(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, usage)
		return 2
	}
	switch args[0] {
	case "help", "-h", "--help":
		fmt.Println(usage)
		return 0
	case "init", "add":
		if len(args) != 3 {
			fmt.Fprintln(os.Stderr, usage)
			return 2
		}
		if err := draft(args[0] == "add", args[1], args[2]); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		fmt.Println("Set expect in gpi.json, review the contract, then run gpi check.")
		return 0
	case "check", "lean":
	default:
		fmt.Fprintln(os.Stderr, usage)
		return 2
	}
	fs := flag.NewFlagSet(args[0], flag.ContinueOnError)
	file := fs.String("spec", defaultSpec, "contract file (source paths are relative to the working directory)")
	var pin *string
	fs.Func("sha256", "required SHA-256 of the approved contract file", func(value string) error {
		pin = &value
		return nil
	})
	timeout := fs.Duration("timeout", 20*time.Second, "timeout per Lean invocation")
	limit := fs.Int("search", ldd.DefaultSearch, "maximum Lean proof retries for unproved loops (0 disables search)")
	asJSON := fs.Bool("json", false, "emit machine-readable results")
	if err := fs.Parse(args[1:]); err != nil || fs.NArg() != 0 || *timeout <= 0 || *limit < 0 || *limit > ldd.MaxSearch || (*asJSON && args[0] == "lean") {
		fmt.Fprintln(os.Stderr, usage)
		return 2
	}
	c, sum, err := readConfig(*file, pin)
	if err == nil {
		err = checkBuild()
	}
	rep := report{Digest: sum, Results: []ldd.Result{}}
	if err != nil {
		rep.Error = err.Error()
		if *asJSON {
			json.NewEncoder(os.Stdout).Encode(rep)
		} else {
			fmt.Fprintln(os.Stderr, err)
		}
		return 2
	}
	if args[0] == "lean" {
		var proofs strings.Builder
		for i, rule := range c.Contracts {
			p, err := ldd.Export(context.Background(), rule, i, *timeout, *limit)
			if err != nil {
				fmt.Fprintln(os.Stderr, err)
				return 2
			}
			proofs.WriteString(p + "\n")
		}
		fmt.Print(proofs.String())
		return 0
	}
	exit := 0
	for i, rule := range c.Contracts {
		r := ldd.CheckWithSearch(context.Background(), rule, i, *timeout, *limit)
		rep.Results = append(rep.Results, r)
		if r.Status != "proved" {
			exit = 1
		}
		if !*asJSON {
			printResult(os.Stdout, r)
		}
	}
	if *asJSON {
		if err := json.NewEncoder(os.Stdout).Encode(rep); err != nil {
			return 2
		}
	}
	return exit
}
