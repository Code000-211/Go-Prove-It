#!/bin/sh
set -eu
cd "$(dirname "$0")"
if ! printf "%s" "${1:-}" | grep -zEq '^[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9][A-Za-z0-9._-]*$' || [ "$#" -ne 1 ]; then
    echo "Usage: sh set-module.sh OWNER/REPOSITORY" >&2
    exit 1
fi
new="github.com/$1"
old=$(go list -m -f '{{.Path}}')
escaped=$(printf '%s' "$old" | sed 's/[.]/[.]/g')
go mod edit -module="$new"
sed -i "s|$escaped|$new|g" lean_test.go cmd/demo/main.go proof/testdata/witness_test.go cmd/gpi/config.go cmd/gpi/main.go README.md
gofmt -w lean_test.go cmd/demo/main.go proof/testdata/witness_test.go cmd/gpi/config.go cmd/gpi/main.go
echo "Module set to $new"
