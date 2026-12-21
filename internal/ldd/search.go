package ldd

import (
	"fmt"
	"strings"
)

// A prefix of length k either contains a first hit, or its sentinel is k.
// The exported lemma checks both the hit and the absence of earlier hits.
func findIndex(slice int, k, key *expr) *expr {
	return &expr{op: "find", bits: -1, index: slice, args: []*expr{k, key}}
}

func (s synthesis) searchKey(cond *expr) (int, *expr) {
	if cond == nil {
		return 0, nil
	}
	var key *expr
	switch cond.op {
	case "read":
		key = boolean(true)
	case "!":
		cond, key = cond.args[0], boolean(false)
	case "==":
		cond, key = cond.args[0], cond.args[1]
		if cond.op != "read" {
			cond, key = key, cond
		}
	default:
		return 0, nil
	}
	if cond.op != "read" || cond.args[0].op != "iter" || cond.args[0].depth() != s.depth || s.varies(key) {
		return 0, nil
	}
	return cond.index, key
}

// Synthesize the state at a value-dependent exit. A counter incremented
// on misses counts elements before the hit. A flag set on a hit records
// whether the prefix contains the requested value.
func (s synthesis) scan(f *expr, c *loopControl, steps, state []*expr) bool {
	if c.breakIndex >= 0 && c.returnIndex >= 0 {
		return false
	}
	flag := max(c.breakIndex, c.returnIndex)
	index, key := s.searchKey(steps[flag])
	if key == nil {
		return false
	}
	k := node("prefix", -1)
	pos := findIndex(index, k, key)
	found := node("<", 0, pos, k)
	state[flag] = found
	for i, step := range steps[:flag] {
		if step == nil {
			continue
		}
		start := f.args[i+1]
		s.width = start.bits
		if step.op == "if" {
			cond, hit, miss := step.args[0], step.args[1], step.args[2]
			if cond.op == "!" && cond.args[0].op == "==" {
				hit, miss = miss, hit
			}
			if miss.op == "prev" && miss.index == i && !s.varies(hit) {
				state[i] = selectValue(found, hit, start)
				continue
			}
			if start.bits > 0 && hit.op == "prev" && hit.index == i {
				if d := s.increment(miss, i); d != nil && !s.varies(d) {
					state[i] = &expr{op: "wrap", index: start.bits, bits: start.bits, args: []*expr{plus(start, times(pos, d))}}
					continue
				}
			}
		}
		if state[i] != nil {
			state[i] = atPrefix(state[i], selectValue(found, plus(pos, num(1, -1)), k))
		}
	}
	if c.returnIndex >= 0 && steps[flag+1] != nil {
		value := transform(steps[flag+1], func(x *expr) *expr {
			if x.depth() != s.depth {
				return x
			}
			if x.op == "iter" {
				return pos
			}
			if x.op == "prev" {
				return state[x.index]
			}
			return x
		})
		if value != nil {
			state[flag+1] = selectValue(found, value, zero(value.bits))
		}
	}
	return true
}

// Provide exactly the prefix fact needed to unfold the search at a step.
func (r leanModel) searchFacts(out *strings.Builder, f *expr, k string) {
	for _, x := range r.candidates[f.group] {
		if x != nil && x.op == "<" && x.args[0].op == "find" {
			idx := x.args[0]
			key := idx.args[1]
			prefix := "  "
			if k == "k" {
				prefix = "      all_goals "
			}
			fmt.Fprintf(out, "%shave _found%d := %s_first _xs%d %s %s\n", prefix, f.group, r.prefix, idx.index, encodeState(r.term(key), key.bits), k)
			return
		}
	}
}

const searchProof = `
def gpiINDEX_find (xs : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if gpiINDEX_find xs v k < k ∨ xs k = v then gpiINDEX_find xs v k else k + 1

theorem gpiINDEX_first (xs : Nat → Nat) (v k : Nat) :
    gpiINDEX_find xs v k ≤ k ∧
    (gpiINDEX_find xs v k < k → xs (gpiINDEX_find xs v k) = v) ∧
    (∀ i, i < gpiINDEX_find xs v k → xs i ≠ v) := by
  induction k with
  | zero => simp [gpiINDEX_find]
  | succ k ih =>
    rw [gpiINDEX_find]
    split <;> grind

`
