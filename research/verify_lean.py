"""Check the finite even-cycle certificate with a local Lean installation.

No networking and no persistent build outputs. Run from research/ with
Lean 4.37.0 on PATH. The optional --full mode also replays a proof export
using leanchecker, leanchecker-paranoid, Lean4Lean and Nanoda.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).with_name("EvenCycle.lean").resolve()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GOALS = (
    "weight_formula", "weighted_limit", "contribution_nonnegative",
    "truncated_nonnegative", "positive_tail", "weighted_bounds", "finite_obstruction",
)


def audit_output(output):
    goals = set()
    for name, axioms in re.findall(
            r"'EvenCycle\.(\w+)' depends on axioms: \[([^\]]*)\]", output):
        extra = set(axioms.split(", ")) - AXIOMS
        if extra:
            raise ValueError(f"Unexpected axiom in {name}: {extra}")
        goals.add(name)
    if goals != set(GOALS):
        raise ValueError(f"Check the axiom reports for {goals ^ set(GOALS)}")


def check(directory, full):
    # Keep the source location as cwd for toolchain managers. Only scratch
    # products appear on the module path in addition to the Lean installation.
    here = SOURCE.parent
    env = dict(os.environ, LEAN_PATH=str(directory))
    options = dict(cwd=here, env=env, check=True)
    subprocess.run(["lean", "--version"], **options)
    obj = directory / "EvenCycle.olean"
    report = subprocess.run(
        ["lean", "-DwarningAsError=true", "-o", str(obj), SOURCE.name],
        stdout=subprocess.PIPE, text=True, **options)
    print(report.stdout, end="", flush=True)
    audit_output(report.stdout)
    if not full:
        return

    subprocess.run(["leanchecker", "-v", "EvenCycle"], **options)
    proof = directory / "proof.jsonl"
    with proof.open("xb") as stream:
        subprocess.run(["leanexport", "EvenCycle", "--",
                        *["EvenCycle."+g for g in GOALS]], stdout=stream, **options)
    for name, switch in (("leanchecker", "--from-export"),
                         ("leanchecker-paranoid", "--from-export"),
                         ("lean4lean", "--import")):
        print("Replaying with", name, flush=True)
        subprocess.run([name, switch, str(proof)], **options)
    config = directory / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(proof), "num_threads": 2,
        "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_to_stdout": True, "print_success_message": True,
    }), encoding="utf-8")
    print("Replaying with Nanoda", flush=True)
    subprocess.run(["nanoda_bin", str(config)], **options)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also require the export and external checker binaries")
    with TemporaryDirectory(prefix="even-cycle-") as tmp:
        check(Path(tmp).resolve(), parser.parse_args().full)
    print("EvenCycle checks passed. See even-cycle.md for the scope.")
