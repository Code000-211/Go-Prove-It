// Package quota illustrates contracts for small, deterministic decisions.
package quota

// Remaining never wraps if usage is already above the limit.
func Remaining(limit, used uint32) uint32 {
	if used >= limit {
		return 0
	}
	return limit - used
}

// Admit checks both the account status and the requested capacity.
func Admit(active bool, used, request, limit uint16) bool {
	if !active || used > limit {
		return false
	}
	free := limit - used
	return request <= free
}

// Charge caps a three-unit fee per item at 3000.
func Charge(items uint32) uint32 {
	if items >= 1000 {
		return 3000
	}
	return 3 * items
}
