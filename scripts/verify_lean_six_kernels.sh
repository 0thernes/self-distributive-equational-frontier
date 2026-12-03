#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# Cross-platform Lean 4.35.0 multi-kernel verification runner (Linux/CI).
set -euo pipefail

cd "$(dirname "$0")/../lean"
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution
echo "PASS: Lean reference + leanchecker + leanchecker-paranoid verified cleanly."
