"""Build the degree-sum proof, audit its axioms and optionally replay it.

Run from research/ with Lean 4.37.0 on PATH. The temporary objects include
the supporting counting and recovery lemmas. No package downloads or network requests.
See robust.md and Robust/Theorem.lean for the scope of verification.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify_clique import AXIOMS, replay
from verify_recovery import check as check_recovery

MODULES = """Repair Exposure Common Motion Generation Gains Repeat Cyclic Residues Window
Mesh Robust Products Short Dense Shores Large Ore Bipartite
Snapshots Together Components Intermediate Theorem""".split()
GOALS = ("localGeneration", "robustRecovery", "oreSearch", "bipartiteSearch",
         "intermediate", "samplesOnAtoms", "tablesExist", "degreeSum",
         "balancedDegreeSum", "minimumDegree", "fastGraph")
TARGETS = tuple("Robust." + name for name in GOALS)


def check(out, full=False):
    check_recovery(out, False)
    here = Path(__file__).resolve().parent
    options = dict(cwd=here, env=dict(os.environ, LEAN_PATH=str(out)), check=True)
    target_dir = out / "Robust"
    target_dir.mkdir()
    reports = {}
    for module in MODULES:
        src = "Robust/" + module + ".lean"
        obj = str(target_dir / (module + ".olean"))
        print("Checking", src, flush=True)
        proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", obj, src],
                              stdout=subprocess.PIPE, text=True, **options)
        print(proc.stdout, end="", flush=True)
        for name, used in re.findall(
                r"'(Robust\.[\w.]+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
            reports[name] = set(used.split(", "))
    if set(reports) != set(TARGETS):
        raise ValueError(f"Missing or extra reports: {set(reports) ^ set(TARGETS)}")
    for name, used in reports.items():
        if used - AXIOMS:
            raise ValueError(f"Unexpected axioms for {name}: {used - AXIOMS}")
    if full:
        replay(out, options, "Robust.Theorem", TARGETS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also require the external checkers in verify_clique.py")
    with TemporaryDirectory(prefix="degree-sum-") as tmp:
        check(Path(tmp).resolve(), parser.parse_args().full)
    print("Robust checks passed. See robust.md for the exact statement.")
