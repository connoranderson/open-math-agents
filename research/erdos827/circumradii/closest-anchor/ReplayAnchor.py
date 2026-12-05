"""Verify the twelve-point closest-pair construction against the pinned libraries."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
fc=Path(sys.argv[1]).resolve()
parent=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else here.parent

def output(args):
    return subprocess.check_output(args,cwd=fc,text=True).strip()

def verified(path,digest):
    assert hashlib.sha256(path.read_bytes()).hexdigest()==digest,path
    return path

assert output(["git","rev-parse","HEAD"])=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert output(["git","-C",str(fc/".lake/packages/mathlib"),"rev-parse","HEAD"])=="0df444a360eaa60ab8c11dca51a86af692955474"
assert "version 4.33.1," in output(["lake","env","lean","--version"])
for line in (here/"SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ")
    verified(here/name,digest)
subprocess.run([sys.executable,str(here/"check_anchored_boxes.py")],check=True)
sources=[]
for line in (here/"dependencies.sha256").read_text().splitlines():
    digest,name=line.split("  ")
    root=fc if name.startswith("FormalConjectures/") else parent
    sources.append((root,name,verified(root/name,digest)))
for module in ["ClosestPaschRoots","ClosestPaschBoxes","ClosestPaschTwelve","ClosestAnchoredFaces"]:
    name=module+".lean"
    sources.append((here,name,here/name))
expected=set((here/"axioms.txt").read_text().splitlines())
audited=set()
with tempfile.TemporaryDirectory() as tmp:
    env=os.environ|{"LEAN_PATH":tmp+os.pathsep+output(["lake","env","printenv","LEAN_PATH"]),"LEAN_NUM_THREADS":"1"}
    for i,(root,name,path) in enumerate(sources,1):
        obj=Path(tmp)/Path(name).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        print("Checking",i,"of",len(sources),name,flush=True)
        proc=subprocess.run(["lean","-j1","-R",str(root),"-o",str(obj),str(path)],cwd=fc,env=env,text=True,capture_output=True)
        if proc.returncode:raise SystemExit(proc.stdout+proc.stderr)
        if root==here:
            print(proc.stdout,end="")
            assert not proc.stderr and "warning:" not in proc.stdout
            for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",proc.stdout):
                assert set(ax.split(", "))<={"propext","Classical.choice","Quot.sound"}
                audited.add(n)
assert audited==expected,(audited,expected)
print("Verified the anchored twelve-point example and its one-sided radius conditions.")
