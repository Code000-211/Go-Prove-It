# Publishing a release

Use a clean checkout of the commit you plan to release. Confirm that GitHub Actions passed on that commit and review any changes to the verification scope.

```sh
sh verify.sh
go vet ./...
go test -race -count=1 ./...
git status --short
```

The working tree should remain clean. Tag the tested commit with a semantic version and create a GitHub release from that tag. Document the supported Go and Lean versions, the proof boundary and any breaking changes.

Use GitHub’s source archives. Generated bindings contain local paths. Review the licenses of linked dependencies before distributing binaries.

For a fork, run `sh set-module.sh OWNER/REPOSITORY` to update the Go module and imports. Check the directory names in the README if you rename the project.
