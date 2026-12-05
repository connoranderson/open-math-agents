"""Check the supplied arithmetic data and optionally replay all Lean certificates."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

root=Path(__file__).resolve().parent
for line in (root/"SHA256SUMS").read_text().splitlines():
    expected,name=line.split("  ",1)
    assert sha256((root/name).read_bytes()).hexdigest()==expected,name
print("Verified the source manifest.",flush=True)
env=os.environ|{"PYTHONDONTWRITEBYTECODE":"1"}
for script in ["verify_hull.py","verify_layers.py"]:
    result=subprocess.check_output([sys.executable,root/script],env=env,text=True)
    print(result,end="",flush=True)
    if script=="verify_layers.py":
        rows=[tuple(map(int,z)) for z in re.findall(r"(\d+) outer vertices, at least\s+(\d+) on next hull:\s+(\d+) rainbow fives",result)]
        assert rows==[(3,16,1869),(4,17,3465),(5,17,2115),(6,17,1069),(7,17,23),(8,18,3816),(9,18,3735),(10,17,546),(11,17,1799),(12,16,1460),(13,14,284),(14,11,363)]
if len(sys.argv)==1:sys.exit(0)
if len(sys.argv)!=2:sys.exit("Usage: python3 replay.py [pinned-formal-conjectures]")
project=Path(sys.argv[1]).resolve()
def capture(command,cwd):
    return subprocess.check_output(command,cwd=cwd,text=True).strip()
assert capture(["git","rev-parse","HEAD"],project)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert capture(["git","rev-parse","HEAD"],project/".lake/packages/mathlib")=="0df444a360eaa60ab8c11dca51a86af692955474"
deps=capture(["lake","env","printenv","LEAN_PATH"],project)
print(capture(["lean","--version"],project),flush=True)
expected={"shadow_refined","apical_cost","class_certificate","total_certificate","hull_fifteen","component_slack","exceptional_cost","saturated_count","path_class_fraction","medium_cycles_required","additional_cycles_required"}
audited=set()
with TemporaryDirectory() as work:
    env=env|{"LEAN_PATH":work+os.pathsep+deps,"LEAN_NUM_THREADS":"1"}
    for module in ["HullCharge","LinkComponentSlack","ComponentBudget"]:
        result=subprocess.run(["lean","-j1","-DwarningAsError=true","-R",str(root),"-o",str(Path(work)/(module+".olean")),str(root/(module+".lean"))],cwd=project,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
        print(result.stdout,end="",flush=True)
        result.check_returncode()
        for name,axioms in re.findall(r"'HullFiftySeven\.([^']+)' depends on axioms:\s*\[([^\]]+)\]",result.stdout):
            assert name not in audited
            assert {x.strip() for x in axioms.split(",")}<={"propext","Classical.choice","Quot.sound"}
            audited.add(name)
assert audited==expected
print("Compiled three Lean modules and verified eleven axiom audits.",flush=True)
