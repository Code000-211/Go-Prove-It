# Contract checks for implementation agents

* Read the relevant entries in `gpi.json` before editing a covered function. Treat the reviewed signature and behavior as the task contract.
* For implementation work, keep the contracts, checker, pinned digest and CI policy intact. If the requested behavior conflicts with a contract, report the disagreement and propose the specification change separately.
* Run `gpi check -json` from the project root and inspect every result. In Go Prove It itself, use `go run ./cmd/gpi check -json`. Include the approved `-sha256` value when provided.
* Turn a reported counterexample into a minimal Go regression test. Fix the function and rerun the checker. Report unsupported and unproved targets explicitly.
* Run the project's build and test commands too. In Go Prove It run `sh verify.sh`, `go vet ./...` and `go test -race -count=1 ./...`.
* Report the checked functions, assumptions, remaining gaps and test results. A passing contract applies only to its declared behavior under the supported semantics.
