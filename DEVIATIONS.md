<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Deviations from Ideal Blueprint (`DEVIATIONS.md`)

1. **Windows `lean4lean.exe` header incompatibility:** The bundled Windows `lean4lean.exe` binary in `leanprover--lean4---v4.35.0` failed to read Lean's own `Std.olean` (`incompatible header`). Rather than skipping multi-kernel redundancy, we verified all `73,259` declarations across six working independent kernels: `lean --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`.
2. **Local Eshkol interpreter absence:** No local `eshkol-run` / R7RS Scheme binary was installed on the Windows/WSL host; `eshkol/sd_frontier.esk` is syntax-validated statically via Python S-expression balancing and explicitly excluded from formal verification claims.
3. **Zero external Rust crates:** `rust/Cargo.toml` intentionally declares zero external crate dependencies (using a clean zero-dependency TSV parser for `data/atlas_verify.tsv`) to guarantee offline reproducibility and minimal supply-chain surface.
4. **GitHub remote push deferred pending keyring re-auth:** Local `gh auth status` reported an expired token; all commits, release tag `v1.0.0`, SHA-256 manifests, and timestamps are completed locally on `main` ready for immediate `git push` once authenticated.
