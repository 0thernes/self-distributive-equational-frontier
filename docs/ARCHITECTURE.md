<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# System Architecture (`docs/ARCHITECTURE.md`)

```mermaid
flowchart LR
    subgraph Formal["Lean 4.35.0 Formal Trust Base (Zero Mathlib, 12,733 Theorems, 6/6 Kernels)"]
      C["Core.lean (QYBE, SkewLeftBrace, Pigeonhole, Nat/Int)"]
      E6["Equation677.lean (LD+E677->E255, Finite Reduction)"]
      BL["BadLaver.lean (A1..A4, Odd Refutation, 2-Adic Tail)"]
      HE["HardEdges.lean (12 Zero-Axiom Deep Proofs)"]
      FZ["FiniteZeropotent.lean (Jezek E316->E320, Q4)"]
      EQ["Equations.lean (410 Chiral Order<=3 Laws)"]
      MO["Models.lean (36 Irreducible Shelves, M48_9)"]
      AE["AtomicEdges/Shard0..3 (855 Atomic Proofs)"]
      CE["ClassEquiv.lean (410->104 Collapse)"]
      QM["QuotientMatrix/Shard00..15 & Dispatch0..7 (10,816 Theorems)"]
      CA["CompleteAtlas.lean (Master 168,100-Pair Theorem)"]
      PS["PalomarSolution.lean & VerifyAxioms.lean"]
    end

    subgraph External["Outside Lean Trust Base (Differential & Classical Aux)"]
      RS["Rust verify_atlas (#![forbid(unsafe_code)])"]
      ZG["Zig / C11 / C++20 / x86-64 ASM / Python Oracle"]
      QS["Moonlab WASM / QGTL / QRNG (Classical CPU)"]
      PP["AMS-LaTeX Paper (paper/main.tex) & Blueprint (docs/site/)"]
    end

    C --> E6
    C --> BL
    C --> HE
    C --> FZ
    C --> EQ
    EQ --> MO
    EQ --> AE
    HE --> AE
    FZ --> AE
    AE --> CE
    MO --> QM
    AE --> QM
    CE --> CA
    QM --> CA
    CA --> PS
    E6 --> PS
    BL --> PS
    PS -.-> External
```

## Module Size & Complexity Discipline
- Every `.lean` file is strictly `< 5,500` lines (Palomar limit: `10,000` lines); `Challenge.lean` and `PalomarChallenge.lean` are `< 120` lines (`< 6 KiB`, Palomar limit: `1,000` lines / `100 KiB`).
- All `410`-way and `104`-way dispatchers use balanced $O(\log N)$ binary decision trees (`depth <= 9`) to avoid unary `Nat.succ` elaboration blowup across all 6 kernels.
- All `816` Knuth–Bendix paramodulation traces compile to pure term-mode Lean proof terms (`Eq.trans`, `Eq.symm`, `congrL`, `congrR`) with zero tactic overhead and zero axioms.
