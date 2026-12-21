package ldd

import (
	"fmt"
	"strings"
)

// Display the checked expressions with Go names. These strings are for
// review only. Lean receives expressions rendered by leanModel.term.
func (t *target) certificate() []LoopHint {
	var out []LoopHint
	for i, h := range t.flow.heads {
		var parts []string
		for _, x := range h.invariant[h.bounds:] {
			parts = append(parts, t.describe(h, x))
		}
		if len(parts) == 0 {
			parts = []string{"true"}
		}
		out = append(out, LoopHint{At: fmt.Sprintf("#%d", i+1), Invariant: strings.Join(parts, " && "), Decreases: t.describe(h, h.measure)})
	}
	return out
}

func (t *target) describe(h *flowHead, e *expr) string {
	switch e.op {
	case "lit":
		return e.value
	case "var":
		n := t.names[e.index]
		if v := t.flow.vars[n]; v != nil && v.op == "slot" {
			return "old(" + n + ")"
		}
		return n
	case "slot":
		n := t.flow.names[e.index]
		if strings.HasPrefix(n, "#index") && h.index != nil && e.index == h.index.index {
			return "counter()"
		}
		return n
	}
	var args []string
	for _, a := range e.args {
		args = append(args, t.describe(h, a))
	}
	op := e.op
	switch op {
	case "!":
		return "!(" + args[0] + ")"
	case "if":
		op = "choose"
	case "term":
		args = append(args, fmt.Sprint(e.index))
	case "wrap":
		op = fmt.Sprintf("wrap%d", e.index)
	case "sum", "find", "read":
		name := strings.TrimSuffix(strings.TrimPrefix(t.names[e.index], "len("), ")")
		switch op {
		case "read":
			return name + "[" + args[0] + "]"
		case "find":
			return "indexOf(" + name + ", " + args[1] + ")"
		}
		return "sum(" + name + ")"
	case "+", "-", "*", "/", "%", "==", "!=", "<", ">", "<=", ">=", "&&", "||":
		if e.bits > 0 && op == "-" {
			// Go subtracts modulo the word size, while Nat truncates at zero.
			args[0] = fmt.Sprintf("pow(2, %d) + %s", e.bits, args[0])
		}
		expr := "(" + args[0] + " " + op + " " + args[1] + ")"
		if e.bits > 0 && (op == "+" || op == "-" || op == "*") {
			return fmt.Sprintf("wrap%d%s", e.bits, expr)
		}
		return expr
	}
	return op + "(" + strings.Join(args, ", ") + ")"
}
