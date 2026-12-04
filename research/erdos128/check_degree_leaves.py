"""Check the Erdős 128 degree proofs using two local project checkouts.

Usage: python3 check_degree_leaves.py OPEN_MATH_AGENTS FORMAL_CONJECTURES [--punctures]

The first checkout supplies the two merged proof files in proofs/. The second
is the project's pinned Lean environment with the OMA reduction modules for
R1, R2.H2.R3 and R3.H2.R1 already built. Each upstream proof is given its own
namespace because both export OMA.solution. For --punctures, also build the
revised R3.H2.R1.H2.R1 module from PR #190101 (its H2 assumes 100 divides
the order). All generated files are temporary.
"""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


SOURCES = (
    ("H1", "VegaExclusion", "f4be1b88886432a2e4a518ad84a0c8744d824ce4"),
    ("H2", "VegaClassification", "bde29790f2bc8c55e1393afb50db5dd5bdec6a28"),
)


def stage_vega(source, module, expected_hash, destination):
    data = source.read_bytes()
    header = f"blob {len(data)}\0".encode()
    if hashlib.sha1(header + data).hexdigest() != expected_hash:
        raise ValueError(f"unexpected Git blob for {source}")
    original = data.decode()
    where = original.index("namespace Erdos128ThmJ")
    namespace = "Accepted" + module
    staged = (original[:where] + f"namespace {namespace}\n"
              + original[where:] + f"\nend {namespace}\n")
    (destination / f"{module}.lean").write_text(staged)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("open_math_agents", type=Path)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--punctures", action="store_true",
                        help="check the neighborhood and edge-deletion results as well")
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    proofs = args.open_math_agents.resolve() / "proofs"
    here = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="erdos128-degree-") as scratch:
        work = Path(scratch).resolve()
        for leaf, module, expected in SOURCES:
            stage_vega(proofs / f"Erdos128.erdos_128.R2.H2.R3.{leaf}.lean",
                       module, expected, work)
        modules = ["ChromaticReduction", "TightDegreeReduction", "VegaExclusion",
                   "VegaClassification", "VegaDegreeLeaf"]
        compiled = {"ChromaticReduction", "VegaExclusion", "VegaClassification"}
        if args.punctures:
            modules.extend(("DominatedDegreeReduction", "PairDeletion", "NeighborhoodCover",
                            "PuncturedResidual"))
            compiled.update(("TightDegreeReduction", "DominatedDegreeReduction", "PairDeletion",
                             "NeighborhoodCover"))
        for module in modules:
            if module not in ("VegaExclusion", "VegaClassification"):
                shutil.copyfile(here / f"{module}.lean", work / f"{module}.lean")
        with (work / "TightDegreeReduction.lean").open("a") as audit:
            for theorem in ("tight_iff_erdos128", "registered_low_iff_erdos128"):
                audit.write(f"\n#print axioms Erdos128Chromatic.{theorem}\n")

        if args.punctures:
            with (work / "PuncturedResidual.lean").open("a") as audit:
                for theorem in ("sharp_hundred_lift", "forced_neighbors",
                                "sparse_of_neighborhood_cover", "sparse_of_punctured_cover",
                                "lift_dominated_four", "near_dominator_puncture",
                                "residual_iff_erdos128"):
                    audit.write(f"\n#print axioms Erdos128PairDeletion.{theorem}\n")

        project_path = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=fc, text=True
        ).rstrip("\n")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(work), project_path)))
        for module in modules:
            print(f"Checking {module}", flush=True)
            cmd = ["lean", f"--root={work}", "-j", "1"]
            if module in compiled:
                cmd.extend(("-o", str(work / f"{module}.olean")))
            subprocess.run([*cmd, str(work / f"{module}.lean")], cwd=fc,
                           env=env, check=True)


if __name__ == "__main__":
    main()
