"""Independent exact-pair tests over all subsets and centers, including possible fixed points."""
from itertools import combinations
from pathlib import Path
from subprocess import run

base=Path(__file__).resolve().parent
jobs=0
for D in range(3,15):
    Aset=range(1,D+2)
    triple=[sum(1 << (x-1) for x in (i,i+d,i+2*d)) for i in Aset for d in range(1,(D+1-i)//2+1)]
    best={}
    for a in range(1<<(D+1)):
        if any((a&t)==t for t in triple):continue
        vals=[i for i in Aset if a>>(i-1)&1]
        pairs={}
        for u,v in combinations(vals,2):pairs[u+v]=pairs.get(u+v,0)+1
        for s,p in pairs.items():best[s%2,p]=max(best.get((s%2,p),0),len(vals))
    for h in (0,1):
        for p in range(1,(D+h)//2+1):
            for k in sorted({2*p,max(2*p,best.get((h,p),0)),max(2*p,best.get((h,p),0)+1)}):
                got=run([base/'exact_layer',*map(str,(D,h,p,k))],capture_output=True,text=True)
                assert (got.returncode==10)==(best.get((h,p),0)>=k),(D,h,p,k,got.stdout)
                assert got.returncode in (0,10),(D,h,p,k,got.returncode,got.stderr)
                if got.returncode==10:
                    lines=got.stdout.splitlines()
                    vals=[int(x) for x in lines[0].split()[1:]]
                    s=int(lines[1].split()[1])
                    assert len(vals)==len(set(vals))==k and max(vals)-min(vals)<=D
                    assert s%2==h and sum(x+y==s for x,y in combinations(vals,2))==p
                    assert not any(a+c==2*b for a,b,c in combinations(sorted(vals),3))
                jobs+=1
print(f'Validated {jobs} complete exact-layer searches against every subset and center for diameters 3 through 14.')
