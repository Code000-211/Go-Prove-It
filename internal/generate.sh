#!/bin/sh
set -eu

if [ "$(go env GOOS)" != linux ] || [ "$(go env CGO_ENABLED)" != 1 ]; then
    echo 'This example requires Linux with CGO_ENABLED=1.' >&2
    exit 1
fi

mkdir -p .build
lean -DwarningAsError=true -o .build/LeanGo.olean -c .build/LeanGo.c LeanGo.lean
export LEAN_PATH="$PWD/.build"
# Re-read the Go source on every run, even if a previous proof was successful.
lean -DwarningAsError=true -R proof -o .build/GoSource.olean proof/GoSource.lean
lean -DwarningAsError=true proof/Correct.lean
lean -DwarningAsError=true internal/Generate.lean
gofmt -w .build/zz_lean.go
mv .build/zz_lean.c zz_lean.c
mv .build/zz_lean.go zz_lean.go
