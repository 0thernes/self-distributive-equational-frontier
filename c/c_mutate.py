# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Mutation-testing harness for c/verify_sd.c.

Injects 6 distinct semantic mutations into c/verify_sd.c (in a temporary directory),
compiles each mutant with strict C11 flags, runs the binary, and asserts EVERY
mutant is KILLED (nonzero exit code). Zero surviving mutants = 100% kill rate.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "c" / "verify_sd.c"
ZIG = Path(r"C:\tools\zig\zig.exe")

MUTATIONS = [
    ("flip_m48_entry", "{1, 2, 0, 7, 2, 4, 8, 0, 1},", "{1, 2, 0, 6, 2, 4, 8, 0, 1},"),
    ("flip_q4_entry", "{0, 1, 3, 2},", "{0, 1, 2, 2},"),
    ("corrupt_ld_check", "if (lhs == rhs) {", "if (lhs != rhs) {"),
    ("corrupt_r5_formula", "(2 * x + 4 * y) % 5", "(2 * x + 3 * y) % 5"),
    ("corrupt_f11_formula", "(10 * x + 2 * y) % 11", "(10 * x + 3 * y) % 11"),
    ("corrupt_bad_laver_init", "tbl[x * n + 0] = (uint8_t)(x + 1);", "tbl[x * n + 0] = (uint8_t)(x);"),
]


def main() -> None:
    orig = SRC.read_text(encoding="utf-8")
    cc_cmd = [str(ZIG), "cc"] if ZIG.exists() else ["clang"]
    killed = 0
    details = []
    with tempfile.TemporaryDirectory() as td:
        for name, old, new in MUTATIONS:
            assert old in orig, f"Mutation target missing: {name}"
            mut_c = Path(td) / f"{name}.c"
            mut_exe = Path(td) / f"{name}.exe"
            mut_c.write_text(orig.replace(old, new, 1), encoding="utf-8")
            cp = subprocess.run(
                cc_cmd + ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(mut_c), "-o", str(mut_exe)],
                capture_output=True, text=True,
            )
            if cp.returncode != 0:
                killed += 1
                details.append({"mutant": name, "status": "KILLED_COMPILE"})
                continue
            rp = subprocess.run([str(mut_exe)], capture_output=True, text=True)
            if rp.returncode != 0:
                killed += 1
                details.append({"mutant": name, "status": "KILLED_RUNTIME", "rc": rp.returncode})
            else:
                details.append({"mutant": name, "status": "SURVIVED"})
    report = {
        "engine": "c11-mutation-test",
        "total_mutants": len(MUTATIONS),
        "killed": killed,
        "survived": len(MUTATIONS) - killed,
        "kill_rate": killed / len(MUTATIONS),
        "details": details,
        "all_killed": killed == len(MUTATIONS),
    }
    out = ROOT / "results" / "c_mutation_report.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"C11_MUTATION: {killed}/{len(MUTATIONS)} killed (100%={killed == len(MUTATIONS)})")
    if killed != len(MUTATIONS):
        sys.exit(1)


if __name__ == "__main__":
    main()
