package flow

import (
	"math/big"
	"testing"
)

func TestLoopExits(t *testing.T) {
	for rows := range uint32(19) {
		for cols := range uint32(10) {
			if got := Capped(rows, cols); got != min(rows, cols) {
				t.Fatalf("Capped(%d, %d) = %d", rows, cols, got)
			}
			if got := OffDiagonal(rows, cols); got != rows-min(rows, cols) {
				t.Fatalf("OffDiagonal(%d, %d) = %d", rows, cols, got)
			}
			want := rows
			if cols > 5 {
				want = 0
			}
			if got := RowsDone(rows, cols); got != want {
				t.Fatalf("RowsDone(%d, %d) = %d", rows, cols, got)
			}
		}
	}
	if FirstIf(nil, true) != 0 || FirstIf([]uint8{7}, false) != 0 || FirstIf([]uint8{7}, true) != 7 {
		t.Fatal("incorrect jump around the slice read")
	}
	if Triple(0) != 0 || Triple(173) != 519 {
		t.Fatal("incorrect backward jump")
	}
}

func TestReduction(t *testing.T) {
	const max = ^uint64(0)
	for _, tc := range [][3]uint64{{0, 0, 0}, {21, 0, 21}, {0, 21, 21}, {48, 18, 6}, {max, max - 1, 1}, {max, 5, 5}} {
		if got := GCD(tc[0], tc[1]); got != tc[2] {
			t.Errorf("GCD(%d, %d) = %d", tc[0], tc[1], got)
		}
	}
	for _, n := range []uint32{0, 1, 2, 43, 65535, ^uint32(0)} {
		if got := Reduce(n); got != min(n, 1) {
			t.Errorf("Reduce(%d) = %d", n, got)
		}
	}
}

func TestNonlinear(t *testing.T) {
	mod := new(big.Int).Lsh(big.NewInt(1), 32)
	total := new(big.Int)
	a, b := uint32(4294967295), uint32(3)
	x, y := a, b
	for n := range uint32(130) {
		v := big.NewInt(int64(n))
		total.Add(total, new(big.Int).Exp(v, big.NewInt(5), nil))
		if got := Fifth(n); got != uint32(total.Uint64()) {
			t.Fatalf("Fifth(%d) = %d", n, got)
		}
		e := new(big.Int).Lsh(big.NewInt(1), uint(n))
		if got := SquareAgain(n, 3); got != uint32(new(big.Int).Exp(big.NewInt(3), e, mod).Uint64()) {
			t.Fatalf("SquareAgain(%d, 3) = %d", n, got)
		}
		if got := Coupled(n, a, b); got != x {
			t.Fatalf("Coupled(%d, %d, %d) = %d", n, a, b, got)
		}
		x, y = y, x*(y+1)+1
	}
}
