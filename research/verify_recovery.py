"""Build the Lean search proof, audit its axioms and optionally replay it.

Run from research/ with Lean 4.37.0 on PATH. The temporary objects include
the whole separator proof. No package downloads or network requests.
See recovery.md and Recovery/Theorem.lean for the scope of verification.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify_clique import AXIOMS, replay
from verify_separator import check as check_separator

MODULES = """Weight Suffix Balance Switches Reserve Prefix Objectives Wall Slots
Pinning Induced Transfer Decision Atomic Fractional Support Contract Shore Glue
Multiplicity Peel Rounding Pool Forcing Plan Budget Description Domain Choices
Decoder Theorem""".split()
GOALS = ("suffixGap", "splitGoals", "pinning", "splitOrRepair", "weighted",
         "twoPerUnit", "forceNear", "shortDescription", "Report.sound",
         "Report.recovers", "existsDecoder", "exactSearch")
TARGETS = tuple("Recovery." + name for name in GOALS)


def check(out, full=False):
    check_separator(out, False)
    here = Path(__file__).resolve().parent
    options = dict(cwd=here, env=dict(os.environ, LEAN_PATH=str(out)), check=True)
    target_dir = out / "Recovery"
    target_dir.mkdir()
    reports = {}
    for module in MODULES:
        src = "Recovery/" + module + ".lean"
        obj = str(target_dir / (module + ".olean"))
        print("Checking", src, flush=True)
        proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", obj, src],
                              stdout=subprocess.PIPE, text=True, **options)
        print(proc.stdout, end="", flush=True)
        for name, used in re.findall(
                r"'(Recovery\.[\w.]+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
            reports[name] = set(used.split(", "))
    if set(reports) != set(TARGETS):
        raise ValueError(f"Missing or extra reports: {set(reports) ^ set(TARGETS)}")
    for name, used in reports.items():
        if used - AXIOMS:
            raise ValueError(f"Unexpected axioms for {name}: {used - AXIOMS}")
    if full:
        replay(out, options, "Recovery.Theorem", TARGETS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also require the external checkers in verify_clique.py")
    with TemporaryDirectory(prefix="recovery-") as tmp:
        check(Path(tmp).resolve(), parser.parse_args().full)
    print("Recovery checks passed. See recovery.md for the exact statement.")
