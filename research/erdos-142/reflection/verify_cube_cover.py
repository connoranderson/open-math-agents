"""Verify all logged CNFs, the volume and disjointness of the cubes, and the positive masks."""
import json,hashlib,re,sys
from pathlib import Path
formula,maskfile,directory=map(Path,sys.argv[1:4])
k,n,card=map(int,sys.argv[4:7])
half=n//2
masks=list(map(int,maskfile.read_text().split()))
assert len(masks)==len(set(masks))
def digest(b):return hashlib.sha256(b).hexdigest()
for mask in masks:
    assert mask.bit_count()*2==card and mask.bit_length()<=half
    full=sum(1<<x for x in range(1,n+1) if min(x,n+1-x)<=half and mask>>(min(x,n+1-x)-1)&1)
    assert full.bit_count()==card
    for d in range(1,(n-1)//(k-1)+1):
        overlap=full
        for j in range(1,k):overlap&=full>>(j*d)
        assert overlap==0
rows=[json.loads(f.read_text()) for f in sorted(directory.glob('result-*.json'))]
head,body=formula.read_text().split('\n',1)
_,_,v,cs=head.split()
covered=[]
total=0
steps=0
sizes=0
for idx,rec in enumerate(rows):
    assert rec['checked'] is True and rec['index']==idx
    assert rec['config'][:3]==[digest(formula.read_bytes()),digest(maskfile.read_bytes()),half]
    pins=rec['pins']
    fixed=sum(1<<i for i,_ in pins);bits=sum(bit<<i for i,bit in pins)
    assert fixed.bit_count()==len(pins) and fixed.bit_length()<=half and bits&~fixed==0
    assert all(((bits^oldbits)&(fixed&oldfixed))!=0 for oldfixed,oldbits in covered)
    covered.append((fixed,bits))
    total+=1<<(half-len(pins))
    selected=sorted(m for m in masks if m&fixed==bits)
    assert len(selected)==rec['solutions']
    cnf=f'p cnf {v} {int(cs)+len(pins)+len(selected)}\n'+body
    cnf+=''.join(f'{(1 if bit else -1)*(i+1)} 0\n' for i,bit in pins)
    cnf+=''.join(' '.join(str(-i-1) for i in range(half) if m>>i&1)+' 0\n' for m in selected)
    assert digest(cnf.encode())==rec['formula_sha256']
    msg=re.fullmatch(r'LRAT.check = true \((\d+) clauses, (\d+) proof steps\)',rec['message'])
    assert msg and int(msg[1])==int(cs)+len(pins)+len(selected)
    steps+=int(msg[2]);sizes+=rec['proof_bytes']
assert total==1<<half,('incomplete cover',len(rows),total,1<<half)
print('complete disjoint cover:',len(rows),'cubes,',len(masks),'verified masks,',steps,'LRAT steps,',sizes,'proof bytes')
