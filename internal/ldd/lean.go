package ldd

import (
	"context"
	"fmt"
	"os/exec"
	"regexp"
	"strconv"
	"strings"
	"time"
)

// No user-controlled identifiers or unparsed text are emitted into Lean.
// Even Boolean inputs use bounded Nat so solver assignments are easy to replay.
func (e *expr) lean() string {
	switch e.op {
	case "var":
		name := fmt.Sprintf("x%d", e.index)
		if e.bits == 0 {
			return "(" + name + " = 1)"
		}
		return name
	case "lit":
		if e.value == "true" {
			return "True"
		}
		if e.value == "false" {
			return "False"
		}
		return e.value
	}
	a := e.args[0].lean()
	if e.op == "!" {
		return "(¬ " + a + ")"
	}
	b := e.args[1].lean()
	switch e.op {
	case "if":
		return "(if " + a + " then " + b + " else " + e.args[2].lean() + ")"
	case "min", "max":
		return "(" + e.op + " " + a + " " + b + ")"
	case "==", "!=":
		eq := equal(a, b, e.args[0].bits)
		if e.op == "!=" {
			return "(¬ " + eq + ")"
		}
		return eq
	case "+", "-", "*":
		if e.bits > 0 {
			mod := fmt.Sprintf("(2 ^ %d)", e.bits)
			if e.op == "-" {
				a += " + " + mod
			}
			return "((" + a + " " + e.op + " " + b + ") % " + mod + ")"
		}
	}
	op := e.op
	switch op {
	case "&&":
		op = "∧"
	case "||":
		op = "∨"
	case "<=":
		op = "≤"
	case ">=":
		op = "≥"
	}
	return "(" + a + " " + op + " " + b + ")"
}

func equal(a, b string, bits int) string {
	if bits == 0 {
		return "(" + a + " ↔ " + b + ")"
	}
	return "(" + a + " = " + b + ")"
}

func bound(i, width int) string {
	if width == 0 {
		width = 1
	}
	return fmt.Sprintf("x%d < 2 ^ %d", i, width)
}

func (t *target) proof(id int) string {
	var out strings.Builder
	fmt.Fprintf(&out, "theorem gpi%d", id)
	for i, w := range t.widths {
		fmt.Fprintf(&out, " (x%d : Nat) (_h%d : %s)", i, i, bound(i, w))
	}
	fmt.Fprintf(&out, " :\n    %s := by\n  first | omega | grind +verbose\n#print axioms gpi%d\n", equal(t.impl.lean(), t.spec.lean(), t.result), id)
	return out.String()
}

// Confirm both reported outputs and all input bounds in the kernel.
func (t *target) refutation(inputs []string, got, want string) string {
	var out strings.Builder
	out.WriteString("theorem witness :\n")
	for i, v := range inputs {
		if v == "true" {
			v = "1"
		} else if v == "false" {
			v = "0"
		}
		fmt.Fprintf(&out, "  let x%d : Nat := %s\n", i, v)
	}
	for i, w := range t.widths {
		fmt.Fprintf(&out, "  %s ∧\n", bound(i, w))
	}
	a, b := t.impl.lean(), t.spec.lean()
	g := (&expr{op: "lit", value: got}).lean()
	w := (&expr{op: "lit", value: want}).lean()
	fmt.Fprintf(&out, "  %s ∧ %s ∧ ¬ %s := by\n  decide +kernel\n#print axioms witness\n", equal(a, g, t.result), equal(b, w, t.result), equal(g, w, t.result))
	return out.String()
}

var assignment = regexp.MustCompile(`\[assign\] x([0-9]+) := ([0-9]+)`)

func (t *target) hints(log string) [][]string {
	var hints [][]string
	for _, part := range strings.Split(log, "[cutsat]") {
		matches := assignment.FindAllStringSubmatch(part, 64)
		if len(matches) == 0 {
			continue
		}
		args := make([]string, len(t.widths))
		for i := range args {
			args[i] = "0"
		}
		for _, m := range matches {
			i, err := strconv.Atoi(m[1])
			if err == nil && i < len(args) {
				args[i] = m[2]
			}
		}
		for i, w := range t.widths {
			if w == 0 {
				args[i] = strconv.FormatBool(args[i] == "1")
			}
		}
		hints = append(hints, args)
	}
	return hints
}

// Do not accept a missing theorem or a proof relying on an extra axiom.
func acknowledged(name, log string) bool {
	prefix := "'" + name + "' "
	for _, line := range strings.Split(log, "\n") {
		if line == prefix+"does not depend on any axioms" {
			return true
		}
		list, ok := strings.CutPrefix(line, prefix+"depends on axioms: [")
		if !ok || !strings.HasSuffix(list, "]") {
			continue
		}
		for _, axiom := range strings.Split(strings.TrimSuffix(list, "]"), ", ") {
			switch axiom {
			case "propext", "Classical.choice", "Quot.sound":
			default:
				return false
			}
		}
		return true
	}
	return false
}

func runLean(ctx context.Context, name, proof string, timeout time.Duration) (string, error) {
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, "lean", "-DwarningAsError=true", "--stdin")
	cmd.Stdin = strings.NewReader(proof)
	raw, err := cmd.CombinedOutput()
	if ctx.Err() != nil {
		return "", ctx.Err()
	}
	log := strings.TrimSpace(string(raw))
	if err == nil && !acknowledged(name, log) {
		return log, fmt.Errorf("missing or invalid proof acknowledgement from Lean")
	}
	return log, err
}
