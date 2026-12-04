"""Rebuild every local Lean module against the pinned Formal Conjectures environment."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
AXIOMS = (
    "'OMA.Orientation.simultaneous_patterns' depends on axioms: "
    "[propext, Classical.choice, Quot.sound]"
)


def output(command, cwd, env):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def require(actual, expected, label):
    if actual != expected:
        raise SystemExit(f"{label}: expected {expected!r}, got {actual!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    fc = parser.parse_args().formal_conjectures.resolve()
    env = os.environ.copy()
    for variable in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(variable, None)
    require(output(["git", "rev-parse", "HEAD"], fc, env), FC_COMMIT, "Formal Conjectures")
    mathlib = fc / ".lake/packages/mathlib"
    require(output(["git", "rev-parse", "HEAD"], mathlib, env), MATHLIB_COMMIT, "Mathlib")
    require((fc / "lean-toolchain").read_text().strip(), TOOLCHAIN, "Lean toolchain")
    lean = output(["lake", "env", "which", "lean"], fc, env)
    built_libraries = output(["lake", "env", "printenv", "LEAN_PATH"], fc, env)
    libraries = [str((fc / path).resolve()) for path in built_libraries.split(os.pathsep)]
    print(output([lean, "--version"], fc, env), flush=True)
    print(f"Mathlib {MATHLIB_COMMIT}", flush=True)
    source = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="pattern-lean-") as scratch:
        build = Path(scratch)
        env["LEAN_PATH"] = os.pathsep.join([str(build), *libraries])
        for name in ("Bound", "Cylinder", "Graph", "SimultaneousPatterns"):
            filename = f"{name}.lean"
            shutil.copyfile(source / filename, build / filename)
            result = subprocess.run(
                [lean, "-DwarningAsError=true", "-o", f"{name}.olean", filename],
                cwd=build, env=env, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, check=False,
            )
            if result.returncode:
                raise SystemExit(result.stdout or f"Lean exited with code {result.returncode}")
            if name == "SimultaneousPatterns":
                require(result.stdout.strip(), AXIOMS, "Kernel dependency audit")
                print(AXIOMS, flush=True)
            else:
                require(result.stdout.strip(), "", filename)
            print(f"Checked {filename}", flush=True)


if __name__ == "__main__":
    main()
