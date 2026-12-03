<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Threat Model (`docs/threat-model.md`)

## Assets Protected
1. **Formal Proof Integrity:** Truth of all `12,733` Lean 4.35.0 theorems and exact axiom footprints (`results/lean_axioms.txt`).
2. **Data & Manuscript Provenance:** Integrity of `data/ld_atlas_complete.json`, `dist/Donahue_2026_Self_Distributive_Equational_Frontier.pdf`, and `dist/arxiv_submission.tar.gz`.
3. **Supply-Chain & Execution Safety:** Zero untrusted runtime dependencies, zero `unsafe` Rust code, strict C11/C++20 compiler hardening.

## Threats & Mitigations
| Threat | Mitigation |
|---|---|
| Hidden `sorry`, `admit`, `native_decide`, or custom axiom | `lake build --wfail` + `VerifyAxioms.lean` + `scripts/check_readme_axioms.py` + 6 independent kernels (`con-leche`, `con-ron`, `nanoda_bin`, `leanchecker`, `leanchecker-paranoid`) |
| Single-kernel bug or environment pollution | Six independent kernels across C++ and Rust implementations + live negative tamper gate proving rejection of false `E48 -> E374` |
| Statement-definition mismatch (vacuous or distorted theorem) | `NonVacuity.lean` + `AdversarialTests.lean` + `docs/STATEMENT_FIDELITY.md` + `PalomarChallenge`/`PalomarSolution` exact signature check |
| Memory-safety bugs in native verifiers | Rust `#![forbid(unsafe_code)]` with 0 external crates; C11 `-Wall -Wextra -Werror -Wconversion -Wshadow`, 100k fuzz harness, ASan/UBSan target, 100% mutation kill |
| Post-publication tampering or backdating | `MANIFEST.sha256` + `data/MANIFEST.sha256` + DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin OpenTimestamps `.ots` |
| XSS / script injection in interactive Blueprint | Strict CSP (`default-src 'self'; style-src 'self'; script-src 'self';`), zero inline scripts, `textContent` DOM rendering (no `innerHTML`) |
