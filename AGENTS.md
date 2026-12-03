<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Agent Instructions (`AGENTS.md` — Canonical Entry Point)

This repository implements **The Chiral Self-Distributive Equational Universe**
(`leanprover/lean4:v4.35.0`, zero Mathlib, `12,733` individually named Lean theorems,
`6/6` independent kernels verified, plus Rust/Zig/C11/C++20/x86-64 ASM/Python/Moonlab/QGTL/QRNG).

## Non-Negotiable Rules
1. **Commit straight to `main`** (unsigned commits/tags, no branch protection, no git hooks, no PR workflows). CI is strictly informational.
2. **Author & legal hygiene:** Always attribute copyright/authorship to `Alexander Stephen Donahue` (ORCID `0009-0006-8168-9648`, `Independent Researcher, Spokane, WA, USA`). Never assert `"0thernes LLC"`.
3. **Lean 4.35.0 integrity:** Zero `sorry` (except excluded `PalomarChallenge.lean`), zero `admit`, zero `native_decide`, zero custom axioms, zero `Classical.choice` on Tracks 1, 3, and 4, zero axioms `[]` on Track 3, every `.lean` file `< 10,000` lines, `module` on line 1.
4. **Honest verification boundaries (R6):** Never fabricate numbers, DOIs, or executions. Explicitly maintain the boundaries in `CLAIMS.md` and `LIMITATIONS.md` (unrestricted finite `E677 -> E255` remains OPEN; infinite `LD + E371 -> E313` remains OPEN; Dehornoy 1998 infinite separation is cited from literature; Moonlab/QGTL/QRNG run classically on CPU outside the Lean trust base).
5. **10-Class Finding Taxonomy (R7):** Classify every audit finding strictly into one of `bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot`.

## Key Verification Commands
- Lean full build + axiom audit: `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean`
- Six-kernel + tamper gate: `python3 scripts/verify_six_kernels.py && python3 scripts/check_readme_axioms.py`
- Full polyglot & tests: `just polyglot && just test`
- White paper: `just paper`
- 3×1,000 hardening cycles: `python3 scripts/harden_3x1000.py`
