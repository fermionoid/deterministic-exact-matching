"""Audit Kernel.lean with Lean 4.37.0. See degree-gap.md for the exact scope."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify_clique import AXIOMS, replay


GOALS = """representative seq combine uniform cliqueBalanced cliqueForced
boardBalanced boardCross boardSame boardReverse boardTranspose cliqueReverse
clip cliqueSize boardSize fill twoIntervals xorBoard xorClique cliqueAll
boardAll boardCut""".split()
TARGETS = tuple("DegreeKernel." + x for x in GOALS)


def check(directory, full=False):
    here = Path(__file__).resolve().parent
    options = dict(cwd=here, env=dict(os.environ, LEAN_PATH=str(directory)), check=True)
    obj = str(directory / "Kernel.olean")
    result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", obj, "Kernel.lean"],
                            stdout=subprocess.PIPE, text=True, **options)
    print(result.stdout, end="", flush=True)
    reports = {name: set(used.split(", ")) for name, used in re.findall(
        r"'(DegreeKernel\.\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)}
    if set(TARGETS) != set(reports):
        raise ValueError("check axiom reports", set(TARGETS) ^ set(reports))
    for name, used in reports.items():
        if used - AXIOMS:
            raise ValueError(name, used - AXIOMS)
    if full:
        replay(directory, options, "Kernel", TARGETS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="replay the proof in four checkers")
    with TemporaryDirectory(prefix="kernel-proof-") as folder:
        check(Path(folder).resolve(), parser.parse_args().full)
    print("Kernel lemma checks passed. See degree-gap.md for the scope.")
