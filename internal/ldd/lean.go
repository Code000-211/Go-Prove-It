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
	if e.op == "wrap" {
		return fmt.Sprintf("(%s %% (2 ^ %d))", a, e.index)
	}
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

func conjunction(conditions []*expr) string {
	parts := make([]string, len(conditions))
	for i, c := range conditions {
		parts[i] = c.lean()
	}
	return strings.Join(parts, " ∧ ")
}

func (t *target) proof(id int) string {
	if t.induction != "" {
		return strings.ReplaceAll(t.induction, "gpiINDEX", fmt.Sprintf("gpi%d", id))
	}
	var out strings.Builder
	fmt.Fprintf(&out, "theorem gpi%d", id)
	for i, w := range t.widths {
		fmt.Fprintf(&out, " (x%d : Nat) (_h%d : %s)", i, i, bound(i, w))
	}
	for i, c := range t.assumptions {
		fmt.Fprintf(&out, " (_a%d : %s)", i, c.lean())
	}
	// Both sides must be defined. Making safety a hypothesis would
	// silently discard precisely the inputs that cause a panic.
	out.WriteString(" :\n")
	for _, checks := range [][]*expr{t.specSafety, t.safety} {
		if len(checks) > 0 {
			fmt.Fprintf(&out, "    %s ∧\n", conjunction(checks))
		}
	}
	fmt.Fprintf(&out, "    %s := by\n  first | omega | grind +verbose\n#print axioms gpi%d\n", equal(t.impl.lean(), t.spec.lean(), t.result), id)
	return out.String()
}

// A genuine witness must satisfy every input constraint. Show a failed
// index check or prove the claimed result(s) on the defined side(s).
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
	var claims []string
	add := func(checks []*expr) {
		if len(checks) > 0 {
			claims = append(claims, conjunction(checks))
		}
	}
	for i, w := range t.widths {
		claims = append(claims, bound(i, w))
	}
	add(t.assumptions)
	if want == undefinedSpec {
		claims = append(claims, "¬ ("+conjunction(t.specSafety)+")")
	} else {
		add(t.specSafety)
		w := (&expr{op: "lit", value: want}).lean()
		claims = append(claims, equal(t.spec.lean(), w, t.result))
		if got == panicResult {
			claims = append(claims, "¬ ("+conjunction(t.safety)+")")
		} else {
			add(t.safety)
			g := (&expr{op: "lit", value: got}).lean()
			claims = append(claims, equal(t.impl.lean(), g, t.result), "¬ "+equal(g, w, t.result))
		}
	}
	fmt.Fprintf(&out, "  %s := by\n  decide +kernel\n#print axioms witness\n", strings.Join(claims, " ∧\n  "))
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
