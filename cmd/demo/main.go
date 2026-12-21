package main

import (
	"fmt"
	"math"

	"github.com/Code000-211/Go-Prove-It"
	"github.com/Code000-211/Go-Prove-It/bounds"
)

func main() {
	fmt.Println("Remaining capacity:", lean.Remaining(100, 70))
	fmt.Println("Exact fit:", lean.InBounds(70, 30, 100))
	fmt.Println("First three code points:", lean.Take("Go🐹 and Lean", 3))

	offset, count := uint64(math.MaxUint64-1), uint64(4)
	fmt.Println("Unchecked addition:", offset+count <= 100)
	fmt.Println("Native Go check:", bounds.InBounds(offset, count, 100))
	fmt.Println("Lean check:", lean.InBounds(offset, count, 100))
}
