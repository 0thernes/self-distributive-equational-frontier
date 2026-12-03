<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Third-Party Notices and Attribution (`THIRD_PARTY_NOTICES.md`)

This repository contains unmodified copies of MIT-licensed files from three upstream
projects by Tsotchke inside `third_party/`, used strictly for the classical CPU
quantum-information Yang–Baxter demonstration in `stack/` (outside the Lean 4.35.0
formal proof trust base):

1. **Moonlab v1.2.1** (`third_party/moonlab/{moonlab.js, moonlab.wasm}`)
   - Upstream commit: `cd3b2347e3739327548708073d7e4ac710cc6a6c`
   - License: MIT (`third_party/moonlab/LICENSE`)
   - Provenance: `third_party/moonlab/PROVENANCE.md`
2. **QGTL — Quantum Geometric Tensor Library** (`third_party/qgtl/`)
   - Upstream commit: `770994aa8ddd858e6bb16eebb25250a7b9f67c96`
   - License: MIT (`third_party/qgtl/LICENSE`)
   - Provenance: `third_party/qgtl/PROVENANCE.md`
3. **quantum_rng** (`third_party/quantum_rng/`)
   - Upstream commit: `1a77e77f803c63883349b658361c06401cd8ceb7`
   - License: MIT (`third_party/quantum_rng/LICENSE`)
   - Provenance: `third_party/quantum_rng/PROVENANCE.md`

External toolchains used during build and verification (not vendored):
- Lean 4.35.0 (`leanprover/lean4:v4.35.0`, Apache-2.0) and bundled external checkers (`leanchecker`, `con-leche`, `con-ron`, `nanoda_bin`, CaDiCaL MIT).
- Rust 1.94.1 (Apache-2.0/MIT), Zig 0.17.1 (MIT), Python 3.13.12 (PSF), Node.js 25.8.2 (MIT), Tectonic 0.17.0 (MIT).

Upstream names are cited solely for attribution and do not imply endorsement.
