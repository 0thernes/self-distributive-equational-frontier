<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Replication Protocol (`REPLICATION.md`)

## Clean-Clone End-to-End Replication

```bash
git clone https://github.com/0thernes/self-distributive-equational-frontier.git
cd self-distributive-equational-frontier

# 1. Verify all 12,733 Lean 4.35.0 theorems (zero warnings) and audit axioms
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && cd ..

# 2. Run all 6 independent Lean kernels + live negative tamper gate
python3 scripts/verify_six_kernels.py
python3 scripts/check_readme_axioms.py

# 3. Run zero-dependency Python oracle, Rust, Zig, C11, C++20, x86-64 ASM, Moonlab, QGTL, QRNG
python3 reference/oracle.py
cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release --bin verify_atlas && cd ..
zig test zig/verify_sd.zig && zig run -O ReleaseFast zig/verify_sd.zig
python3 tests/test_all.py
python3 scripts/mutation_check.py
python3 c/c_mutate.py
node stack/sd_moonlab.cjs

# 4. Recompile frozen AMS-LaTeX PDF (0 warnings, 0.00 pt overfull) & verify SHA-256 manifest
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs && cd ..
python3 scripts/harden_3x1000.py
```

## Independent Replication Log

| Date | Replicator | Environment | Scope Verified | Outcome |
|---|---|---|---|---|
| 2026-12-03 | Alexander Stephen Donahue (author clean-room check) | Windows 11 x86-64, Lean 4.35.0, Rust 1.94.1, Zig 0.17.1, Node 25.8.2, Python 3.13.12, Tectonic 0.17.0 | All 6 Lean kernels (`12,733` theorems / `73,259` decls), Rust/Zig/C11/C++20/ASM/Moonlab/QGTL/QRNG, 100k fuzz, 12/12 mutants killed, clean-room arXiv tarball rebuild, 3x1,000 hardening cycles | PASS (0 errors, 0 warnings) |
