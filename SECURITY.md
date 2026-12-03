<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Security Policy (`SECURITY.md`)

## Supported Versions
| Version | Supported |
|---|---|
| `1.0.x` | Yes |

## Reporting a Vulnerability or Proof-Soundness Defect
Report security vulnerabilities, build-script issues, or proof-soundness / statement-fidelity concerns privately to `0_0@0thernes.art` (Alexander Stephen Donahue) or open a GitHub issue labeled `bug` or `hole`.

- No credentials, secrets, or network services are required to build or verify this repository.
- Rust verification crates enforce `#![forbid(unsafe_code)]` with zero external crate dependencies.
- Lean 4.35.0 proofs are independently re-checked by six distinct kernels with zero `sorryAx` and zero `native_decide`.
