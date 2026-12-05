"""Rebuild the dependency closure in a temporary directory and check the phase axiom audits."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

source = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()

def output(*args):
    return subprocess.check_output(list(args), cwd=repo, text=True).strip()

assert output("git", "rev-parse", "HEAD") == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert output("git", "-C", str(repo/".lake/packages/mathlib"), "rev-parse", "HEAD") == "0df444a360eaa60ab8c11dca51a86af692955474"
assert "version 4.33.1," in output("lake","env","lean","--version")
statement=Path("FormalConjectures/ErdosProblems/827.lean")
assert (repo/statement).read_bytes()==(source/statement).read_bytes()
leaves={"PhaseChord.full","PhaseChord.except_one","PhaseChord.one_phase_ne",
        "PhaseChord.radius_of_product","PhaseChord.two_remaining_match"}
audited=set()
with tempfile.TemporaryDirectory() as tmp:
    env=os.environ|{"LEAN_PATH":tmp+os.pathsep+output("lake","env","printenv","LEAN_PATH"),"LEAN_NUM_THREADS":"1"}
    for name in (source/"modules.txt").read_text().splitlines():
        obj=(Path(tmp)/name).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        print("Checking",name,flush=True)
        log=subprocess.run(["lean","-j1","-R",str(source),"-o",str(obj),str(source/name)],
                            env=env,cwd=repo,capture_output=True,text=True)
        if log.returncode:raise RuntimeError(log.stdout+log.stderr)
        if name in ("PhaseChord.lean","PhaseCollision.lean"):
            print(log.stdout,end="")
            assert not log.stderr and "warning:" not in log.stdout
            for theorem,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",log.stdout):
                assert set(axioms.split(", ")) <= {"propext","Classical.choice","Quot.sound"}
                audited.add(theorem)
assert audited==leaves,(audited,leaves)
print("Verified all five phase lemmas using the ordinary Lean kernel.")
