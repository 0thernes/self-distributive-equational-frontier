# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that README.md embeds results/lean_axioms.txt verbatim."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AXIOMS = ROOT / "results" / "lean_axioms.txt"
README = ROOT / "README.md"


def main() -> None:
    ax = AXIOMS.read_text(encoding="utf-8").strip()
    rd = README.read_text(encoding="utf-8")
    if ax not in rd:
        print("FAIL: README.md does not contain verbatim results/lean_axioms.txt!", file=sys.stderr)
        sys.exit(1)
    for bad in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if bad in ax:
            print(f"FAIL: Banned axiom {bad!r} found in lean_axioms.txt!", file=sys.stderr)
            sys.exit(1)
    print(f"PASS: README.md embeds verbatim lean_axioms.txt ({len(ax.splitlines())} audited theorems, zero banned axioms).")


if __name__ == "__main__":
    main()
