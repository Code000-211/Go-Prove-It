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
func (e *expr) lean() string { return leanModel{}.term(e) }

func (r leanModel) term(e *expr) string {
	switch e.op {
	case "slot":
		name := fmt.Sprintf("_v%d", e.index)
		if e.bits == 0 {
			return "(" + name + " = 1)"
		}
		return name
	case "term":
		return projection("("+r.prefix+"_ref"+r.inputs+" "+r.term(e.args[0])+")", e.group, e)
	case "refIndex":
		return "_k"
	case "refValue":
		return projection("_old", e.group, e)
	case "prefix":
		return "_k"
	case "iter":
		return counter(e.depth())
	case "prev":
		arity := 1
		if e.scope != nil {
			arity = e.scope.arity
		}
		return projection(r.previous[e.depth()], arity, e)
	case "fold":
		return projection(r.call(e, r.term(e.args[0])), (len(e.args)-1)/2, e)
	case "allSteps":
		f := e.args[0]
		n := r.term(f.args[0])
		i := counter(f.depth())
		return fmt.Sprintf("(∀ %s : Nat, %s < %s → %s)", i, i, n, r.step(f).term(e.args[1]))
	case "read":
		x := fmt.Sprintf("(_xs%d %s)", e.index, r.term(e.args[0]))
		if e.bits == 0 {
			return "(" + x + " = 1)"
		}
		return x
	case "find":
		key := e.args[1]
		return fmt.Sprintf("(%s_find _xs%d %s %s)", r.prefix, e.index, encodeState(r.term(key), key.bits), r.term(e.args[0]))
	case "sum":
		return fmt.Sprintf("(%s_sum _xs%d %s)", r.prefix, e.index, r.term(e.args[0]))
	case "sumPowers":
		return "(" + r.prefix + "_powers " + r.term(e.args[1]) + " " + r.term(e.args[0]) + ")"
	case "sumSquares":
		x := r.term(e.args[0])
		return fmt.Sprintf("(%[1]s * (%[1]s + 1) * (2 * %[1]s + 1) / 6)", x)
	case "sumCubes":
		x := r.term(node("triangle", -1, e.args[0]))
		return "(" + x + " * " + x + ")"
	case "factorial":
		return "(" + r.prefix + "_factorial " + r.term(e.args[0]) + ")"
	case "gcd":
		return "(Nat.gcd " + r.term(e.args[0]) + " " + r.term(e.args[1]) + ")"
	case "pow":
		return "(" + r.term(e.args[0]) + " ^ " + r.term(e.args[1]) + ")"
	case "triangle":
		x := r.term(e.args[0])
		return "(" + x + " * (" + x + " + 1) / 2)"
	case "var":
		if r.replace && r.count == e.index {
			return "_k"
		}
		name := fmt.Sprintf("x%d", e.index)
		if r.local {
			name = "_" + name
		}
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
	a := r.term(e.args[0])
	if e.op == "wrap" {
		return fmt.Sprintf("(%s %% (2 ^ %d))", a, e.index)
	}
	if e.op == "!" {
		return "(¬ " + a + ")"
	}
	b := r.term(e.args[1])
	switch e.op {
	case "if":
		return "(if " + a + " then " + b + " else " + r.term(e.args[2]) + ")"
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
				// Put the symbolic operand last so Lean does not unfold a
				// machine modulus into billions of Nat successors.
				a = mod + " + " + a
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

func (r leanModel) conjunction(conditions []*expr) string {
	parts := make([]string, len(conditions))
	for i, c := range conditions {
		parts[i] = r.term(c)
	}
	return strings.Join(parts, " ∧ ")
}

func (t *target) proof(id int) string {
	if t.induction != "" {
		return strings.ReplaceAll(t.induction, "gpiINDEX", fmt.Sprintf("gpi%d", id))
	}
	var out strings.Builder
	r := t.model(fmt.Sprintf("gpi%d", id))
	r.definitions(&out, t)
	if t.flow != nil {
		r.flowDefinitions(&out, t, true)
	}
	fmt.Fprintf(&out, "theorem gpi%d", id)
	for i, w := range t.widths {
		fmt.Fprintf(&out, " (x%d : Nat) (_h%d : %s)", i, i, bound(i, w))
	}
	for _, s := range r.sequences {
		i := s.length.index
		fmt.Fprintf(&out, " (_xs%d : Nat → Nat) (_hxs%d : ∀ j, _xs%d j < 2 ^ %d)", i, i, i, max(s.elem, 1))
	}
	for i, c := range t.assumptions {
		fmt.Fprintf(&out, " (_a%d : %s)", i, r.term(c))
	}
	// Both sides must be defined. Making safety a hypothesis would
	// silently discard precisely the inputs that cause a panic.
	out.WriteString(" :\n")
	for _, checks := range [][]*expr{t.specSafety, t.safety} {
		if len(checks) > 0 {
			fmt.Fprintf(&out, "    %s ∧\n", r.conjunction(checks))
		}
	}
	if t.flow != nil {
		r.proveFlow(&out, t)
	} else {
		fmt.Fprintf(&out, "    %s := by\n", equal(r.term(t.impl), r.term(t.spec), t.result))
		r.prove(&out, t)
	}
	fmt.Fprintf(&out, "#print axioms gpi%d\n", id)
	return out.String()
}

// A genuine witness must satisfy every input constraint. Show a failed
// index check or prove the claimed result(s) on the defined side(s).
func (t *target) refutation(inputs []string, got, want string) string {
	var out strings.Builder
	r := t.model("witness")
	r.definitions(&out, t)
	if t.flow != nil {
		r.defineWitness(&out, t)
	}
	if got == cycleResult {
		out.WriteString(cycleProof)
	}
	out.WriteString("theorem witness :\n")
	for i, v := range inputs {
		if v == "true" {
			v = "1"
		} else if v == "false" {
			v = "0"
		}
		fmt.Fprintf(&out, "  let x%d : Nat := %s\n", i, v)
	}
	for _, s := range r.sequences {
		fmt.Fprintf(&out, "  let _xs%d : Nat → Nat := fun j => ", s.length.index)
		for i, sample := range s.samples {
			fmt.Fprintf(&out, "if j = %d then x%d else ", i, sample.index)
		}
		out.WriteString("0\n")
	}
	var claims []string
	add := func(checks []*expr) {
		if len(checks) > 0 {
			claims = append(claims, r.conjunction(checks))
		}
	}
	for i, w := range t.widths {
		claims = append(claims, bound(i, w))
	}
	add(t.assumptions)
	if want == undefinedSpec {
		claims = append(claims, "¬ ("+r.conjunction(t.specSafety)+")")
	} else {
		add(t.specSafety)
		w := (&expr{op: "lit", value: want}).lean()
		claims = append(claims, equal(r.term(t.spec), w, t.result))
		if t.flow != nil {
			claims = append(claims, r.flowClaims(t, got, w)...)
		} else if got == panicResult {
			claims = append(claims, "¬ ("+r.conjunction(t.safety)+")")
		} else {
			add(t.safety)
			g := (&expr{op: "lit", value: got}).lean()
			claims = append(claims, equal(r.term(t.impl), g, t.result), "¬ "+equal(g, w, t.result))
		}
	}
	if got == cycleResult {
		r.proveCycle(&out, t, claims)
		return out.String()
	}
	fmt.Fprintf(&out, "  %s := by\n", strings.Join(claims, " ∧\n  "))
	if len(t.folds) == 1 && t.impl.op == "fold" && !t.indexed && len(t.impl.args) == 3 && t.impl.progress(0, t.impl.args[0]) != nil {
		// Reprove the closed form before evaluating large counts. A Go
		// witness calculation alone cannot justify a recurrence result.
		if len(inputs) > 0 {
			fmt.Fprintf(&out, "  intro%s\n", r.inputs)
		}
		r.prove(&out, t)
	} else {
		out.WriteString("  decide +kernel\n")
	}
	out.WriteString("#print axioms witness\n")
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
