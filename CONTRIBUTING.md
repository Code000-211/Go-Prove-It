# Contributing to Go Prove It

Follow the [setup instructions](README.md#try-it) and run the checks from the repository root.

```sh
sh verify.sh
go vet ./...
go test -race -count=1 ./...
go run ./cmd/demo
```

Format Go changes with `gofmt`. Keep generated bindings, native binaries and toolchain directories out of commits. The generated files contain local installation paths.

## Changing a proof

Explain the property and its assumptions in your pull request. For changes to the supported Go fragment, update the parser, renderer, evaluator and [verification guide](VERIFICATION.md) together. Include a passing example and a failing one. The exact source check is sensitive to formatting.

## Changing the bridge

Exercise the generated API from Go. For new types, explain ownership, lifetime and conversion rules. Include boundary inputs and concurrent callers where relevant.

## Changing toolchains

Update `lean-toolchain` and the matching Linux release checksum in the [CI workflow](.github/workflows/ci.yml). Check runtime initialization and linker flags against the new Lean release.

Use [private reporting](SECURITY.md) for suspected vulnerabilities.
