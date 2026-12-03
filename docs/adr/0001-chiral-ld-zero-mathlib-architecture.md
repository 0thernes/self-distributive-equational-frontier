<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# ADR 0001: Zero-Mathlib Lean 4.35.0 Architecture & Chiral LD Scope

- **Status:** Accepted (2026-12-03)
- **Context:** Large-scale equational formalizations that pull Mathlib incur multi-gigabyte cache dependencies, slow external checker exports (`leanexport`), and incidental `Classical.choice` leakage.
- **Decision:** Build the entire `SelfDistributive` library (`12,733` named theorems across all five tracks) directly on bare `leanprover/lean4:v4.35.0` with `autoImplicit = false`, zero Mathlib dependencies, Palomar `module` headers, and explicit constructive finite Pigeonhole (`Decidable.em` / `Fin` induction).
- **Consequences:** All six independent Lean kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) verify the complete `73,259`-declaration export cleanly in minutes; Track 3 achieves `[]` zero axioms and Tracks 1 & 4 achieve zero `Classical.choice`.
