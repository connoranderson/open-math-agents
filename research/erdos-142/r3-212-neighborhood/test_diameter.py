"""Cross-check neighborhoods on Z by enumerating normalized candidate sets and all translations."""
from itertools import combinations
from pathlib import Path
from random import Random
from subprocess import run
p=Path(__file__).resolve().parent
rng=Random(4583714)
jobs=0
for n in range(5,13):
    span=n-1
    sets=[]
    for size in range(1,n+1):
        for A in combinations(range(1,n+1),size):
            if A[0]==1 and all(c not in A for i,a in enumerate(A) for b in A[i+1:] for c in [2*b-a]):
                sets.append(frozenset(A))
    seeds=rng.sample([a for a in sets if len(a)>=3],min(6,sum(len(a)>=3 for a in sets)))
    for a in seeds:
        seed={x+1 for x in a}
        for r in range(min(4,len(seed))):
            best=max(len(b) for b in sets if any(len(seed-{x+t for x in b})<=r for t in range(min(seed)-max(b),max(seed)-min(b)+1)))
            for goal in sorted({1,max(1,best-len(seed)),best-len(seed)+1}):
                data=' '.join(map(str,sorted(seed)))
                cmd=run([p/'radius',str(n+1),str(r),str(goal),str(span)],text=True,input=data,capture_output=True)
                assert cmd.returncode in (0,10),(cmd.returncode,cmd.stderr)
                assert (cmd.returncode==10)==(best>=len(seed)+goal),(n,seed,r,goal,best,cmd.stdout)
                if cmd.returncode==10:
                    word,k,*v=cmd.stdout.split();S=set(map(int,v))
                    assert word=='TARGET' and int(k)==len(S) and len(seed-S)<=r
                    assert max(S)-min(S)<=span and len(S)>=len(seed)+goal
                    assert all(2*b-a not in S for a,b in combinations(sorted(S),2))
                jobs+=1
print(f'Checked {jobs} diameter-restricted searches against exhaustive translated sets.')
