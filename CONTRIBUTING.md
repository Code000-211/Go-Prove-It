# Contributing to Go Prove It

Follow the [setup instructions](README.md#check-your-own-go-project) and run the checks from the repository root.

```sh
sh verify.sh
go vet ./...
go test -race -count=1 ./...
go run ./cmd/demo
```

Format Go changes with `gofmt`. Keep generated bindings, native binaries and toolchain directories out of commits. The generated files contain local installation paths.

## Changing contracts or the CLI

Run `go test ./cmd/gpi ./internal/ldd` for a focused check. The CLI integration test builds a temporary consumer module and independently checks an overflow witness. It needs Lean to run.

Review [gpi.json](gpi.json) separately from implementation changes. The workflow pins its SHA-256. The verification script also pins the [advanced examples](examples/advanced/gpi.json), [induction examples](examples/induction/gpi.json), [nested loop examples](examples/nested/gpi.json), [loop exit examples](examples/control/gpi.json) and [control flow examples](examples/flow/gpi.json). An intentional requirement change needs an updated digest after review. Keep [LDD.md](LDD.md), [ADVANCED.md](ADVANCED.md) and the CLI tests aligned with the modeled language.

## Changing a proof

Explain the property and its assumptions in your pull request. For changes to the supported Go fragment, update the parser, renderer, evaluator and [verification guide](VERIFICATION.md) together. Include a passing example and a failing one. The exact source check is sensitive to formatting.

## Changing the bridge

Exercise the generated API from Go. For new types, explain ownership, lifetime and conversion rules. Include boundary inputs and concurrent callers where relevant.

## Changing toolchains

Update `lean-toolchain` and the matching Linux release checksum in [ci-check.sh](internal/ci-check.sh). Check runtime initialization and linker flags against the new Lean release.

Use [private reporting](SECURITY.md) for suspected vulnerabilities.
