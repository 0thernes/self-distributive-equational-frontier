# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""AST source-code mutation testing for reference/oracle.py.

Mutates operators/constants inside `reference/oracle.py` in memory/temp copy,
re-runs `verify_all(export_tsv=False)`, and requires a 100% kill rate (every
mutant MUST fail verification!).
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ORACLE = ROOT / "reference" / "oracle.py"

MUTATIONS = [
    ("flip_shelf_eq", "if rx[ry[z]] != rxy[rx[z]]:", "if rx[ry[z]] == rxy[rx[z]]:"),
    ("corrupt_m48_cell", "[1, 2, 0, 7, 2, 4, 8, 0, 1],", "[1, 2, 0, 6, 2, 4, 8, 0, 1],"),
    ("corrupt_q4_cell", "[0, 1, 3, 2],", "[0, 1, 2, 2],"),
    ("corrupt_true_count", "assert true_pairs == 69069", "assert true_pairs == 69070"),
    ("corrupt_laver_init", "tbl[x][0] = x + 1", "tbl[x][0] = x"),
    ("corrupt_r5_coeff", "(2 * x + 4 * y) % 5", "(2 * x + 3 * y) % 5"),
]


def main() -> None:
    orig = ORACLE.read_text(encoding="utf-8")
    killed = 0
    details = []
    with tempfile.TemporaryDirectory() as td:
        for name, old, new in MUTATIONS:
            assert old in orig, f"Target missing: {name}"
            mut_py = Path(td) / f"mut_{name}.py"
            # Preserve ROOT pointing to repo root
            mut_src = orig.replace("ROOT = Path(__file__).resolve().parent.parent", f"ROOT = Path(r'{ROOT}')")
            mut_src = mut_src.replace(old, new, 1)
            mut_src = mut_src.replace("export_tsv=True", "export_tsv=False")
            mut_py.write_text(mut_src, encoding="utf-8")
            p = subprocess.run([sys.executable, str(mut_py)], capture_output=True, text=True)
            if p.returncode != 0:
                killed += 1
                details.append({"mutant": name, "status": "KILLED", "rc": p.returncode})
            else:
                details.append({"mutant": name, "status": "SURVIVED"})
    report = {
        "engine": "python-ast-mutation-test",
        "target": "reference/oracle.py",
        "total_mutants": len(MUTATIONS),
        "killed": killed,
        "survived": len(MUTATIONS) - killed,
        "kill_rate": killed / len(MUTATIONS),
        "details": details,
        "all_killed": killed == len(MUTATIONS),
    }
    out = ROOT / "results" / "python_mutation_report.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PYTHON_MUTATION: {killed}/{len(MUTATIONS)} killed (100%={killed == len(MUTATIONS)})")
    if killed != len(MUTATIONS):
        sys.exit(1)


if __name__ == "__main__":
    main()
