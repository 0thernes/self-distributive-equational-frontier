<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Contributing (`CONTRIBUTING.md`)

Independent replications, countermodels for the two explicit open frontiers
(`OPEN_INFINITE`: `LD + E371 -> E313`; `OPEN_FRONTIER`: unrestricted finite `E677 -> E255`),
and formalizations of Dehornoy (1998) are welcome.

## Verification Standards
1. All Lean 4 contributions must build cleanly under `lake build --wfail` on `leanprover/lean4:v4.35.0` with `autoImplicit = false`, zero Mathlib, zero `sorry`, zero `native_decide`, and zero custom axioms.
2. Every mathematical finding or defect must be classified under the 10-class Build Standard taxonomy (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).
3. Code is contributed under Apache-2.0 and documentation under CC-BY-4.0.
