<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Upgrading Guide (`UPGRADING.md`)

`v1.0.0` is the initial stable release of `self-distributive-equational-frontier`.

## Upgrading Lean Toolchains
- This repository pins `leanprover/lean4:v4.35.0` in `lean/lean-toolchain` with zero Mathlib dependency.
- Future Lean minor releases should re-run `lake build --wfail`, `lake env lean VerifyAxioms.lean`, and `python3 scripts/verify_six_kernels.py` to confirm zero warnings and identical axiom footprints.

## Breaking-Change Policy
- The canonical numbering `Eq0..Eq409` in `SelfDistributive.Equations` and the six headline theorem signatures in `PalomarChallenge.lean` / `PalomarSolution.lean` are frozen across `1.x` releases.
