"""Independent small-interval regression, including every interval placement."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess

base=Path(__file__).resolve().parent
def invoke(exe,args,data=None):
    return subprocess.run([base/exe,*map(str,args)],input=data,text=True,capture_output=True,check=True).stdout
def free(A):
    return all(2*b-a not in A for a,b in combinations(sorted(A),2))
cases=0
for n in range(4,13):
    indices=range(n//2)
    for D in (n-1,n):
        ambient=range(D+1)
        eligible=[set(A) for k in range(D+2) for A in combinations(ambient,k) if free(set(A))]
        for k in range(1,n//2+1):
            listed=invoke("interval",[n,k])
            L={tuple(sorted(int(x)-1 for x in row.split())) for row in listed.splitlines()}
            direct={C for C in combinations(indices,k) if free(set(C)|{n-1-i for i in C})}
            assert L==direct,(n,D,k)
            assert len(L)==len(listed.splitlines())
            target=n
            exp=Counter()
            for C in direct:
                A=set(C)|{n-1-x for x in C}
                best=0
                for translation in range(-min(A),D-max(A)+1):
                    image={x+translation for x in A}
                    best=max(best,max(len(R) for R in eligible if image<=R))
                exp[min(best,target)]+=1
            got=Counter()
            run=invoke("diameter",[n,target,D],listed)
            for row in run.splitlines():
                if row.startswith('max '):
                    _,size,num=row.split();got[int(size)]=int(num)
                if row.startswith('example '):
                    A={int(x) for x in row.split()[1:]}
                    assert max(A)-min(A)<=D and free(A)
            assert got==exp,(n,D,k,got,exp)
            cases+=1
print(f'Validated {cases} complete enumerations and all extension histograms by direct subsets.')
