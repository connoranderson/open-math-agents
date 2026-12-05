"""Rebuild the exact dependency closure for the 58-point theorem."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
fc=Path(sys.argv[1]).resolve()
prior=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else here.parent
pin='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
mathpin='0df444a360eaa60ab8c11dca51a86af692955474'

def output(args,wd):
    return subprocess.check_output(args,cwd=wd,text=True).strip()

assert output(['git','rev-parse','HEAD'],fc)==pin
assert output(['git','rev-parse','HEAD'],fc/'.lake/packages/mathlib')==mathpin
assert 'version 4.33.1,' in output(['lake','env','lean','--version'],fc)
entries={}
for ln in (here/'SHA256SUMS').read_text().splitlines():
    digest,name=ln.split('  ')
    path=here/name
    assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest()==digest,name
for ln in (here/'dependencies.sha256').read_text().splitlines():
    digest,name=ln.split('  ')
    root=fc if name.startswith('FormalConjectures/') else prior
    path=root/name
    assert hashlib.sha256(path.read_bytes()).hexdigest()==digest,name
    entries[name]=(path,root)
for name in ['UncoveredCharge.lean','ChargeCount.lean','FiftyEightFull.lean']:
    entries[name]=(here/name,here)
expected=(here/'axioms.txt').read_text().splitlines()
with tempfile.TemporaryDirectory() as tmp:
    obj=Path(tmp)
    env=os.environ|{'LEAN_PATH':tmp+os.pathsep+output(['lake','env','printenv','LEAN_PATH'],fc),'LEAN_NUM_THREADS':'1'}
    seen=[]
    for i,(name,(path,root)) in enumerate(entries.items(),1):
        dest=obj/Path(name).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
        print('Checking',i,'of',len(entries),name,flush=True)
        p=subprocess.run(['lean','-j1','-R',str(root),'-o',str(dest),str(path)],cwd=fc,env=env,
             text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:raise SystemExit(p.stdout)
        if root==here:
            print(p.stdout,end='')
            if 'warning:' in p.stdout:raise SystemExit('Warning in new proof module')
            seen.extend(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",p.stdout))
    audited={name for name,deps in seen if set(deps.split(', '))<={'propext','Classical.choice','Quot.sound'}}
    assert set(expected)<=audited and len(audited)==len(seen),(expected,seen)
print('Verified the 58-point bound and three quantitative corollaries.')
