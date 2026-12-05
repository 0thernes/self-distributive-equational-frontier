# Falsifiability & Independent Refutation Protocol (`self-distributive-equational-frontier`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)
**Scope Boundary:** Infinite-algebra generalizations and unrestricted open conjectures (including unrestricted `mo-321773` unboundedness of odd Bad Laver first-row periods $p_{2^N(2k+1),1}$) remain **OPEN** unless explicitly proved in the finite/structural scope below.

## 1. Machine-Checked Lean 4.35.0 Falsification Criteria
Every proof module in `lean/` compiles under Lean 4.35.0 with zero Mathlib, `autoImplicit = false`, `relaxedAutoImplicit = false`, `--wfail`, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (`VerifyAxioms.lean` strictly within `[propext, Classical.choice, Quot.sound]`).

- **Concrete falsifiers:**
  1. **410 × 410 Finite Equational Atlas (`CompleteAtlas.lean`):** Producing any finite left self-distributive magma (shelf) satisfying equation $E_i$ and violating $E_j$ for any pair marked as a proved implication, or proving $E_i \Rightarrow E_j$ on finite shelves for any pair marked as a refuted non-implication.
  2. **Bad Laver Homomorphism & `mo-321773` Bridge (`BadLaver.lean`, `MO321773Bridge.lean`):** Producing any $m \ge 1$ where the first-row period $p_{4m,1}$ is odd or $p_{8m,1}$ is not divisible by 4, or any index $n \in \{1,3,5,9,31,49,71,2,6,10,14,34,4,20,28,8,24,40\}$ where the exact Bad Laver period disagrees with the certified theorem.
  3. **Axiom & Tamper Audit:** Running `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean` and verifying `python scripts/check_readme_axioms.py`. Injecting `sorry`, mutating a witness model, or violating `AdversarialTests.lean` must fail cleanly.

## 2. Independent Polyglot Cross-Checks
- Python oracle + unit tests + AST mutation check: `python reference/oracle.py && python tests/test_all.py && python scripts/mutation_check.py`
- Safe Rust verifier (`#![forbid(unsafe_code)]`, 168,100 pairs): `cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release --bin verify_atlas`
- ISO C11 (`-Werror` + ASan/UBSan + 100k fuzzer), C++20 `constexpr`, x86-64 ASM, and Moonlab WASM 6-qubit QYBE check.
