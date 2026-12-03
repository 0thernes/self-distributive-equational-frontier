<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# ADR 0002: Balanced $O(\log N)$ Binary-Tree Dispatch & Pure Term-Mode KB Replay

- **Status:** Accepted (2026-12-03)
- **Context:** Naive `match v with | 0 => ... | 409 => ...` elaborates into quadratic $O(N^2)$ nested `Nat.succ` decision trees, hitting `whnf` heartbeat timeouts on `ClassEquiv` and `maxRecDepth` on linear `List.foldl 410`.
- **Decision:**
  1. Emit all `410`-way and `104`-way dispatchers and proof switches as balanced binary trees of depth `7–9` using `Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo` (zero `omega`, zero `Classical.choice`).
  2. Replace linear `List.foldl` sums in `CompleteAtlas` with fuel-bounded structural recursion `sumRangeAux` (depth `10`).
  3. Compile all `816` Rust Knuth–Bendix paramodulation traces directly to pure zero-axiom term-mode Lean expressions (`Eq.trans`, `Eq.symm`, `congrL`, `congrR`) sharded into `< 5,500`-line files.
- **Consequences:** Complete clean build of all `48` Lean jobs completes in under `25s` with zero warnings under `--wfail` and `0` errors across all six independent kernels.
