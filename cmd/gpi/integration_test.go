package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"testing"
)

func TestExternalModule(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		if os.Getenv("CI") != "" {
			t.Fatal(err)
		}
		t.Skip("Lean is required for the CLI integration test")
	}
	bin := filepath.Join(t.TempDir(), "gpi")
	if out, err := exec.Command("go", "build", "-o", bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("building gpi: %v\n%s", err, out)
	}
	dir := t.TempDir()
	write := func(name, content string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	run := func(ok bool, args ...string) []byte {
		t.Helper()
		cmd := exec.Command(bin, args...)
		cmd.Dir = dir
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		out, err := cmd.Output()
		if (err == nil) != ok || cmd.ProcessState == nil || cmd.ProcessState.ExitCode() < 0 {
			t.Fatalf("gpi %v: %v\n%s\n%s", args, err, out, stderr.String())
		}
		return out
	}

	write("go.mod", "module example.org/quota\n\ngo 1.22\n")
	toolchain, err := os.ReadFile("../../lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	write("lean-toolchain", string(toolchain))
	const head = "package quota\nfunc Fits(start, count, size uint64) bool {\n"
	const safe = "return start <= size && count <= size-start\n}\n"
	write("check.go", head+safe)
	run(true, "init", "check.go", "Fits")
	run(false, "check", "-json") // A blank expectation is not a proof.

	raw, err := os.ReadFile(filepath.Join(dir, "gpi.json"))
	if err != nil {
		t.Fatal(err)
	}
	var spec struct {
		Version   int                 `json:"version"`
		Contracts []map[string]string `json:"contracts"`
	}
	if err := json.Unmarshal(raw, &spec); err != nil || len(spec.Contracts) != 1 {
		t.Fatalf("unexpected generated contract: %s", raw)
	}
	spec.Contracts[0]["expect"] = "start + count <= size"
	raw, err = json.Marshal(spec)
	if err != nil {
		t.Fatal(err)
	}
	write("gpi.json", string(raw))
	type result struct {
		Status, Got, Want string
		Inputs            map[string]string
	}
	check := func(status string) result {
		t.Helper()
		data := run(status == "proved", "check", "-json")
		var report struct{ Results []result }
		if err := json.Unmarshal(data, &report); err != nil || len(report.Results) != 1 || report.Results[0].Status != status {
			t.Fatalf("expected %s, got %s", status, data)
		}
		return report.Results[0]
	}
	check("proved")
	run(false, "init", "check.go", "Fits")
	pin := fmt.Sprintf("%x", sha256.Sum256(raw))
	run(false, "check", "-sha256", "")
	write("gpi.json", string(raw)+"\n")
	run(false, "check", "-sha256", pin)
	write("gpi.json", string(raw))
	t.Run("reject alternate builds", func(t *testing.T) {
		t.Setenv("GOFLAGS", "-tags=other")
		run(false, "check", "-json")
	})
	write("check.go", head+"answer := make(chan bool)\ngo func(){answer <- start <= size && count <= size-start}()\nreturn <-answer\n}\n")
	if out := run(true, "check"); !bytes.Contains(out, []byte("model fork-join")) || bytes.Contains(out, []byte("  max ")) {
		t.Fatalf("unexpected fork/join scope: %s", out)
	}
	write("check.go", head+"return start+count <= size\n}\n")
	// With start fixed at zero the addition cannot overflow. The same
	// implementation must fail below when the bound is removed.
	bounded := bytes.Replace(raw, []byte(`"expect":`), []byte(`"max":{"start":0},"expect":`), 1)
	write("gpi.json", string(bounded))
	if out := run(true, "check"); !bytes.Contains(out, []byte("model bounded")) || !bytes.Contains(out, []byte(`max {"start":0}`)) {
		t.Fatalf("missing proof scope: %s", out)
	}
	write("gpi.json", string(raw))
	bad := check("counterexample")
	input := func(name string) uint64 {
		n, err := strconv.ParseUint(bad.Inputs[name], 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		return n
	}
	sum, carry := bits.Add64(input("start"), input("count"), 0)
	if sum > input("size") || carry != 1 || bad.Got != "true" || bad.Want != "false" {
		t.Fatalf("invalid overflow witness: %+v", bad)
	}
	write("check.go", head+"panic(0)\n"+safe)
	run(false, "check", "-json")
	write("check.go", head+safe)
	write("gpi.json", `{"version":1,"contracts":[]}`)
	run(false, "check", "-json")

	t.Run("loop search budget", func(t *testing.T) {
		// In the first few iterations i stays below 50. That observation
		// is not inductive. A later proposal drops it and keeps a+b.
		write("check.go", `package quota
func Finish(a, b uint16) uint16 {
    var i uint16
    for a != 0 || b != 0 {
        if i > 50 { i = 0 }
        i++
        if a > 0 { a-- } else { b-- }
    }
    return a + b
}`)
		const contract = `{"version":1,"contracts":[{"file":"check.go","package":"quota","signature":"Finish(a, b uint16) uint16","expect":"0"}]}`
		write("gpi.json", contract)
		pin := fmt.Sprintf("%x", sha256.Sum256([]byte(contract)))
		run(false, "check", "-search", "-1")
		run(false, "lean", "-search", "9")
		checkSearch := func(budget, status string, attempts int) {
			t.Helper()
			args := []string{"check", "-json", "-sha256", pin}
			if budget != "" {
				args = append(args, "-search", budget)
			}
			data := run(status == "proved", args...)
			var got report
			if err := json.Unmarshal(data, &got); err != nil || len(got.Results) != 1 || got.Results[0].Status != status {
				t.Fatalf("unexpected result with budget %q: %s", budget, data)
			}
			s := got.Results[0].Search
			if attempts == 0 {
				if s != nil {
					t.Fatalf("search was disabled: %s", data)
				}
				return
			}
			if s == nil || s.Attempts != attempts || got.Digest != pin {
				t.Fatalf("unexpected search count or digest with budget %q: %s", budget, data)
			}
			if status == "unproved" && len(s.Loops) != 0 ||
				status == "proved" && (len(s.Loops) != 1 || s.Loops[0].Decreases != "(a + b)") {
				t.Fatalf("unexpected certificate with budget %q: %s", budget, data)
			}
		}
		checkSearch("0", "unproved", 0)
		checkSearch("1", "unproved", 1)
		checkSearch("", "proved", 2)
		if raw, err := os.ReadFile(filepath.Join(dir, "gpi.json")); err != nil || string(raw) != contract {
			t.Fatal("proof search edited the approved contract")
		}
	})
}
