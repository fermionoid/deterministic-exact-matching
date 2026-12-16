"""Build the Lean proof from source, audit its axioms and optionally replay it.

No network requests. Uses a private temporary build directory and the
Lean installation on PATH. See the scope note in augment-separator.md.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify_clique import AXIOMS, check as check_clique, replay

MODULES = ("Counts", "Weights", "Averaging", "Exposure", "Pieces", "Segment",
           "Contact", "Deficiency", "Layer", "Main", "Barrier", "Odd", "Theorem",
           "Scales", "Buckets", "Profile", "Adaptive")
TARGETS = ("Separator.longAugmentation", "Separator.longSeparator",
           "Separator.adaptiveSeparator")


def check(out, full=False):
    check_clique(out, False)
    here = Path(__file__).resolve().parent
    options = dict(cwd=here, env=dict(os.environ, LEAN_PATH=str(out)), check=True)
    target_dir = out / "Separator"
    target_dir.mkdir()
    reports = {}
    for module in MODULES:
        src = "Separator/" + module + ".lean"
        obj = str(target_dir / (module+".olean"))
        print("Checking", src, flush=True)
        proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", obj, src],
                              stdout=subprocess.PIPE, text=True, **options)
        print(proc.stdout, end="", flush=True)
        for name, used in re.findall(
                r"'(Separator\.\w+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
            reports[name] = set(used.split(", "))
    for name in TARGETS:
        if name not in reports or reports[name] - AXIOMS:
            raise ValueError(f"Missing or unexpected axiom report for {name}: {reports}")
    if full:
        replay(out, options, "Separator.Adaptive", TARGETS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="require external checkers in addition to Lean")
    with TemporaryDirectory(prefix="exposure-") as tmp:
        check(Path(tmp).resolve(), parser.parse_args().full)
    print("Separator checks passed. See augment-separator.md for the exact statement.")
