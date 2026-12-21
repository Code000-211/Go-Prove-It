#!/bin/sh
set -eu
cd "$(dirname "$0")"

echo "Checking gpi.json contracts"
go run ./cmd/gpi check

echo 'Checking advanced contracts and replaying the exported proofs'
advanced=examples/advanced/gpi.json
digest=f8cff228ba73ac633fb1a90914cc5cfb97775e328ac99354600db6114c7f56de
go run ./cmd/gpi check -spec "$advanced" -sha256 "$digest"
mkdir -p .build
go run ./cmd/gpi lean -spec "$advanced" -sha256 "$digest" > .build/Advanced.lean
lean -DwarningAsError=true .build/Advanced.lean

echo 'Checking the induction examples and replaying their proofs'
induction=examples/induction/gpi.json
digest=c5f8c3e6daa4bbb94a75a7b79f5412d2dfd545585466ce024f83ad0814774856
go run ./cmd/gpi check -spec "$induction" -sha256 "$digest"
go run ./cmd/gpi lean -spec "$induction" -sha256 "$digest" > .build/Induction.lean
lean -DwarningAsError=true .build/Induction.lean

echo 'Checking inferred invariants and replaying the nested loop proofs'
nested=examples/nested/gpi.json
digest=dfc7a3f4f333cf548a0ac0c4ff6d5080a283bef7dca6803c2513a38286d2eb75
go run ./cmd/gpi check -spec "$nested" -sha256 "$digest"
go run ./cmd/gpi lean -spec "$nested" -sha256 "$digest" > .build/Nested.lean
lean -DwarningAsError=true .build/Nested.lean

echo 'Checking loop exits and nonlinear invariants'
control=examples/control/gpi.json
digest=40c307575def40367d47334ee952dc85975f09d1e7d861c8e942326a79c8f761
go run ./cmd/gpi check -spec "$control" -sha256 "$digest"
go run ./cmd/gpi lean -spec "$control" -sha256 "$digest" > .build/Control.lean
lean -DwarningAsError=true .build/Control.lean

echo 'Checking control flow, termination and nonlinear recurrences'
flow=examples/flow/gpi.json
digest=cb809d22b802494109d99e688e40677b1b109627d9af195805d84a1cac4811ef
go run ./cmd/gpi check -spec "$flow" -sha256 "$digest"
go run ./cmd/gpi lean -spec "$flow" -sha256 "$digest" > .build/Flow.lean
lean -DwarningAsError=true .build/Flow.lean

echo 'Checking loop proof search and replaying the discovered certificates'
search=examples/search/gpi.json
digest=a589f3b1747187b633d26e166d9faf702ac9c1e73eb9bfff059a837e1c38772f
go run ./cmd/gpi check -spec "$search" -sha256 "$digest"
go run ./cmd/gpi lean -spec "$search" -sha256 "$digest" > .build/Search.lean
lean -DwarningAsError=true .build/Search.lean

echo 'Checking the original Go file and the Lean implementation'
go generate ./...
go test -count=1 ./...

# Exercise the identical proof on two temporary Go implementations.
# The path used by include_str is relative to the copy of GoSource.lean.
check_variant() {
    dir=".build/$1"
    mkdir -p "$dir/bounds" "$dir/proof"
    cp proof/GoSource.lean "$dir/proof/"
    awk -v expr="$2" '/^\treturn / { $0 = "\treturn " expr } { print }' \
        bounds/bounds.go > "$dir/bounds/bounds.go"
    export LEAN_PATH="$PWD/$dir:$PWD/.build"
    lean -DwarningAsError=true -R "$dir/proof" -o "$dir/GoSource.olean" "$dir/proof/GoSource.lean"
}

echo 'Checking the alternative Go implementation with guarded addition'
check_variant guarded 'offset <= offset+count && offset+count <= size'
lean -DwarningAsError=true proof/Correct.lean

echo 'Checking what happens when the overflow guard is removed'
check_variant unchecked 'offset+count <= size'
if lean -DwarningAsError=true proof/Correct.lean > "$dir/rejection.log" 2>&1; then
    echo 'Unexpectedly accepted the faulty function' >&2
    exit 1
fi
# A build failure by itself is insufficient evidence of an arithmetic bug.
if ! grep -Fq 'omega could not prove the goal' "$dir/rejection.log"; then
    cat "$dir/rejection.log" >&2
    exit 1
fi
echo 'Lean rejected the unchecked addition. Proving and running a counterexample'
lean -DwarningAsError=true proof/testdata/Counterexample.lean
cp proof/testdata/witness_test.go "$dir/bounds/"
go test -v -count=1 "./$dir/bounds"
