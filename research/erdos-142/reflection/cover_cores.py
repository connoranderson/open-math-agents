"""Build disjoint cubes for a complete list of reflection masks and replay each exclusion.

Arguments: base CNF, list of masks, orbit count, work directory, leaf capacity,
first leaf index, number of leaves. Set CADICAL and LEAN to the executables.
"""
import hashlib,json,os,subprocess,sys,time
from pathlib import Path
formula,maskfile=map(Path,sys.argv[1:3])
m=int(sys.argv[3])
directory=Path(sys.argv[4]);cap,first,count=map(int,sys.argv[5:8])
root=Path(__file__).resolve().parent
directory.mkdir(parents=True,exist_ok=True)
seeds=sorted(map(int,maskfile.read_text().split()))
assert len(seeds)==len(set(seeds)) and all(0<=x<1<<m for x in seeds)
header,body=formula.read_text().split('\n',1)
_,_,vs,cs=header.split()
def leaves(rows,pins):
    if len(rows)<=cap:
        yield pins,rows
        return
    choices=[i for i in range(m) if i not in pins]
    counts={i:sum(x>>i&1 for x in rows) for i in choices}
    i=min(choices,key=lambda v:(abs(len(rows)-2*counts[v]),v))
    for bit in (0,1):
        sub=[x for x in rows if x>>i&1==bit]
        yield from leaves(sub,pins|{i:bit})
tree=list(leaves(seeds,{}))
print("leaves",len(tree),"rows",len(seeds),"maximum depth",max(len(p) for p,_ in tree),flush=True)
assert sum(len(rows) for _,rows in tree)==len(seeds)
def digest(data):return hashlib.sha256(data).hexdigest()
config=[digest(formula.read_bytes()),digest(maskfile.read_bytes()),m,cap]
for index,(pins,rows) in enumerate(tree):
    if not first<=index<first+count:continue
    log=directory/f'result-{index:04d}.json'
    if log.exists():
        old=json.loads(log.read_text())
        if old.get("config")==config and old.get("checked") is True:continue
    pre=directory/f'leaf-{index:04d}'
    cnf=pre.with_suffix('.cnf');prf=pre.with_suffix('.lrat')
    with cnf.open('w') as f:
        print('p cnf', vs, int(cs)+len(pins)+len(rows),file=f)
        f.write(body)
        for i,bit in pins.items():print((1 if bit else -1)*(i+1),0,file=f)
        for row in rows:print(*(-i-1 for i in range(m) if row>>i&1),0,file=f)
    start=time.monotonic()
    s=subprocess.run([os.environ.get('CADICAL','cadical'),'-q','--lrat','-t',os.environ.get('CASE_SECONDS','240'),cnf,prf],capture_output=True,text=True)
    if s.returncode!=20:
        print('unresolved leaf',index,s.returncode,flush=True)
        if prf.exists():prf.unlink()
        continue
    check=subprocess.run([os.environ.get('LEAN','lean'),'--run',root/'VerifyLRAT.lean',cnf,prf],capture_output=True,text=True)
    if check.returncode or 'LRAT.check = true' not in check.stdout:
        raise RuntimeError(str([index,check.stdout,check.stderr]))
    info={'config':config,'index':index,'pins':list(pins.items()),'solutions':len(rows),'checked':True,
          'formula_sha256':digest(cnf.read_bytes()),'proof_sha256':hashlib.file_digest(prf.open('rb'),'sha256').hexdigest(),
          'proof_bytes':prf.stat().st_size,'seconds':round(time.monotonic()-start,2),'message':check.stdout.strip()}
    log.write_text(json.dumps(info)+'\n')
    print(index,len(rows),info['seconds'],info['message'],flush=True)
    if not os.environ.get('KEEP_PROOFS'):
        prf.unlink()
        cnf.unlink()
