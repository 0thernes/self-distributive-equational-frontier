<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Verification Run Log (`docs/run-log.md`)

| Timestamp (UTC) | Stage | Command / Artifact | Observed Result |
|---|---|---|---|
| 2026-12-03 | Atlas Synthesis | `python/finalize_ld_atlas.py` | 410 chiral eqs, 104 finite classes, 105 general classes, 36 minimal irreducible shelves (peak order-9 `M_{48,9}`), 855/855 atomic proofs resolved, `168,100/168,100` finite pairs (`69,069` TRUE, `99,031` FALSE, `0` OPEN). |
| 2026-12-03 | Lean 4.35.0 Build | `lake build --wfail` + `VerifyAxioms.lean` | 48 jobs built, `12,733` named theorems, 0 errors, 0 warnings, 0 `sorryAx`, 0 `native_decide`, 0 `Classical.choice` on Tracks 1, 3, 4, `[]` zero axioms on Track 3. |
| 2026-12-03 | 6-Kernel Audit | `scripts/verify_six_kernels.py` | `lean --wfail` PASS, `leanchecker --fresh` PASS (75.4s), `leanchecker-paranoid --fresh` PASS (94.1s), `con-leche --verified` PASS (71,822 decls, 20.2s), `con-ron --verified` PASS (71,822 decls, 13.9s), `nanoda_bin` PASS (73,259 decls, 0 errors, 79.2s), live tamper gate PASS (`rc=1`). |
| 2026-12-03 | Polyglot Suite | Rust / Zig / C11 / C++20 / ASM / Python | Rust `clippy -D warnings` + `verify_atlas` PASS; Zig 4/4 tests PASS; C11 `-Werror` + 100k fuzz + 6/6 mutants killed; C++20 `constexpr` PASS; x86-64 ASM PASS; Python oracle + 6/6 AST mutants killed. |
| 2026-12-03 | Classical Quantum Stack | Moonlab WASM / QGTL / QRNG | 500 6-qubit QYBE `max err = 0.00`, unitarity `4.44e-16`, tampered `0.6554`, purity `0.625`; QGTL 120/120 orth (`0.00`), metric err `6.862e-9`; QRNG 5/5 bit-exact words match Moonlab. |
| 2026-12-03 | AMS-LaTeX Paper | `tectonic -X compile main.tex` + arXiv clean-room | 12-page PDF (`232.5 KiB`), 0 warnings, `0.00 pt` overfull, 0 underfull, all 12 pages visually inspected; clean-room `arxiv_submission.tar.gz` rebuild PASS. |
