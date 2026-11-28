"""Rebuild the complete formula and the case partition behind each LRAT report."""
from collections import Counter
import hashlib, itertools, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
root=Path.cwd()
records=[json.loads(s) for s in (root/'checks-64.jsonl').read_text().splitlines()]
def digest(b):return hashlib.sha256(b).hexdigest()
seen=set()
totals=Counter()
with tempfile.TemporaryDirectory() as tmp:
    dest=Path(tmp)
    for n in [116,117]:
        base=f'orbit-5-{n}-64.cnf'
        shutil.copyfile(root/base,dest/base)
        for first in range(1,28):
            group=[r for r in records if (r['n'],r['first'])==(n,first)]
            expected=[()] if (n,first)!=(116,1) else list(itertools.product(*[(-b,b) for b in [2,9,18,27]]))
            assert sorted(tuple(r['pins']) for r in group)==sorted(expected)
            subprocess.run([sys.executable,here/'multi_extra.py','5',str(n),'64','69','116','maximal'],
                           env=os.environ|{'OUTPUT_DIR':tmp,'FIRST_ORBIT':str(first)},check=True,stdout=subprocess.DEVNULL)
            formula=(dest/f'extras-5-{n}-64-69-116-maximal-first{first}.cnf').read_bytes()
            header,body=formula.split(b'\n',1)
            _,_,nv,nc=header.decode().split()
            assert len(body.splitlines())==int(nc)
            for r in group:
                key=n,first,tuple(r['pins'])
                assert key not in seen
                seen.add(key)
                assert r['source']==digest(formula)
                constructed=formula
                if r['pins']:
                    h=f"p cnf {nv} {int(nc)+len(r['pins'])}\n".encode()
                    constructed=h+body+''.join(f'{x} 0\n' for x in r['pins']).encode()
                assert digest(constructed)==r['formula']
                m=re.fullmatch(r'LRAT.check = true \((\d+) clauses, (\d+) proof steps\)',r['report'])
                assert m and int(m[1])==int(nc)+len(r['pins'])
                assert re.fullmatch(r'[0-9a-f]{64}',r['proof'])
                totals[n]+=int(m[2])
assert len(seen)==len(records)==69
for n,num in sorted(totals.items()):print(n,'verified initial formulas and partition;',num,'recorded checked LRAT actions')
print('complete',len(seen),'cases;',sum(totals.values()),'recorded checked LRAT actions')
