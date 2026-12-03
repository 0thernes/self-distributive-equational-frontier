# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# Task runner for The Chiral Self-Distributive Equational Universe

set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --list

# Reproduce the entire verified pipeline from a clean clone
reproduce: lean kernels polyglot test paper figures harden audit

# Run all formal proof, kernel, polyglot, and unit/mutation verifiers
verify: lean kernels polyglot test

# Build all 48 default Lean 4.35.0 modules (12,733 theorems) with zero warnings
lean:
    cd lean && lake build --wfail
    cd lean && lake env lean VerifyAxioms.lean

# Run all 6 independent Lean 4.35.0 type-checking kernels + live negative tamper gate
kernels:
    python3 scripts/verify_six_kernels.py
    python3 scripts/check_readme_axioms.py

# Build and execute Rust, Zig, C11 (-Werror + fuzz + mutation), C++20, ASM, Moonlab, QGTL, QRNG
polyglot:
    python3 reference/oracle.py
    cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release --bin verify_atlas
    zig test zig/verify_sd.zig && zig run -O ReleaseFast zig/verify_sd.zig
    mkdir -p results/bin
    zig cc -std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow c/verify_sd.c -o results/bin/verify_sd_c11 && results/bin/verify_sd_c11
    zig cc -std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow c/fuzz_sd.c -o results/bin/fuzz_sd_c11 && results/bin/fuzz_sd_c11
    python3 c/c_mutate.py
    zig c++ -std=c++20 -O2 -Wall -Wextra -Werror cpp/verify_sd.cpp -o results/bin/verify_sd_cpp20 && results/bin/verify_sd_cpp20
    zig cc -O2 -Wall -Wextra -Werror asm/sd_kernel.S asm/test_asm.c -o results/bin/test_asm && results/bin/test_asm
    node stack/sd_moonlab.cjs
    zig cc -std=c11 -O2 -Ithird_party/qgtl/include -Ithird_party/qgtl/stub stack/sd_qgtl.c third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c -lm -o results/bin/sd_qgtl && results/bin/sd_qgtl
    zig cc -std=c11 -O2 -Wall -Wextra -Werror stack/sd_qrng.c -o results/bin/sd_qrng && results/bin/sd_qrng

# Optional AddressSanitizer/UBSan run on Linux/macOS (informational)
sanitize:
    mkdir -p results/bin
    cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror c/verify_sd.c -o results/bin/verify_sd_asan && results/bin/verify_sd_asan

# Run Python unit, property, adversarial, and mutation tests
test:
    python3 tests/test_all.py
    python3 scripts/mutation_check.py

# Regenerate Okabe-Ito figures, TikZ data tables, and interactive Blueprint JSON
figures:
    python3 scripts/generate_figures.py

# Compile AMS-LaTeX white paper via Tectonic (0 warnings, 0.00 pt overfull)
paper:
    mkdir -p paper/build
    cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
    cp paper/build/main.pdf dist/Donahue_2026_Self_Distributive_Equational_Frontier.pdf

# Execute the 1,000-check non-redundant indexed hardening suite (Cycle 3 verification)
harden:
    python3 scripts/harden_3x1000.py --cycle 3

# Run Build Standard v1.2.0 compliance audit
audit:
    bash scripts/audit-repo.sh
