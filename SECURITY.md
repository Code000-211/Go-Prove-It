# Reporting a vulnerability

Use **Security → Report a vulnerability** on GitHub if available. If private reporting is unavailable, open a public issue asking for a private contact channel without including sensitive details.

Include the affected revision, platform, impact and a minimal reproduction in your private report. Remove credentials and personal information.

Building this project executes Go, Lean, C and shell code. Review changes before running them. The proofs cover the properties described in [LDD.md](LDD.md) and [VERIFICATION.md](VERIFICATION.md). Review changes to the specification and workflow separately. Keep the approved digest and action revision under independent control. Treat the compiler, native runtime and foreign function interface as trusted dependencies.
