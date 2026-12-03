<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# AI Assistance Disclosure, Tool Pinning & Budget (`docs/AI.md`)

## Scope of AI Assistance
This repository does **not** ship, train, fine-tune, or call any AI model at runtime (`flags.ai: false`, `flags.ml: false`).
Autonomous AI coding and reasoning assistants (Google Antigravity / Gemini) assisted the author, Alexander Stephen Donahue, during development with:
- Equational solver prototyping (`python/solve_ld_atlas.py`, `rust/src/bin/kb_prover.rs`)
- Lean 4.35.0 formalization and binary-tree dispatcher engineering (`lean/`)
- Polyglot differential verifiers (`rust/`, `zig/`, `c/`, `cpp/`, `asm/`, `stack/`)
- Automated 3×1,000 hardening checks and AMS-LaTeX manuscript drafting

## Trust Boundary & Verification Budget
- **Zero trust placed in AI outputs:** Every formal claim is independently checked from first principles by six distinct Lean 4.35.0 kernels (`lean --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) with a live negative tamper gate (`rc = 1` on false `E48 -> E374`).
- **Compute / API budget:** Runtime AI inference budget is `\$0` (zero runtime model calls, zero API keys required). All computations execute deterministically offline on standard CPU hardware.
- **Citation integrity:** Every bibliography entry in `paper/references.bib` was live-verified against Crossref and arXiv APIs (`docs/LITERATURE_SEARCH_LOG.md`), catching and correcting the `dehornoy1998` page range (`1967–1978`).
