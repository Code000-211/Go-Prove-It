#!/usr/bin/env bash
# Build the verifier from the pinned action, independent of the target module.
set -euo pipefail
: "${GPI_APPROVED:?Set spec-sha256 to the reviewed SHA-256 of the contract file}"
root="$GITHUB_ACTION_PATH"
work=$(mktemp -d "$RUNNER_TEMP/gpi.XXXXXXXX")
version=$(sed 's/^.*:v//' "$root/lean-toolchain")
archive="$work/lean.tar.zst"
curl -fsSL --retry 3 "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst" -o "$archive"
echo "dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1  $archive" | sha256sum -c -
tar --zstd -xf "$archive" -C "$work"
export PATH="$work/lean-$version-linux/bin:$PATH"
echo "$work/lean-$version-linux/bin" >> "$GITHUB_PATH"
GOWORK=off go build -C "$root" -buildvcs=false -o "$work/gpi" ./cmd/gpi
"$work/gpi" check -spec "$GPI_SPEC" -sha256 "$GPI_APPROVED"
