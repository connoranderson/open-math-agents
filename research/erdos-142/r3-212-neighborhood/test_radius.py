"""Compare minimum-cover search with an exhaustive list of all progression-free masks."""
from pathlib import Path
from random import Random
from subprocess import run

here = Path(__file__).resolve().parent
rng = Random(518912)
trials = 0
for n in range(5, 16):
    triples = [
        (1 << a) | (1 << (a+d)) | (1 << (a+2*d))
        for a in range(n) for d in range(1, (n-1-a)//2+1)
    ]
    free = [s for s in range(1 << n) if all(s & t != t for t in triples)]
    seeds = rng.sample([s for s in free if s.bit_count() >= 3], min(7, sum(s.bit_count() >= 3 for s in free)))
    for seed in seeds:
        data = ' '.join(str(i+1) for i in range(n) if (seed >> i) & 1)
        for r in range(min(4, seed.bit_count())):
            best = max(s.bit_count() for s in free if (seed & ~s).bit_count() <= r)
            for goal in {1, 2, max(1,best-seed.bit_count()), best-seed.bit_count()+1}:
                p = run([here/'radius',str(n),str(r),str(goal)],text=True,input=data,capture_output=True)
                assert p.returncode in (0,10), (p.returncode, n,seed,r,goal)
                assert (p.returncode==10)==(best>=seed.bit_count()+goal), (n,seed,r,goal,best)
                if p.returncode==10:
                    word,k,*points=p.stdout.split()
                    witness=sum(1 << (int(i)-1) for i in points)
                    assert word=='TARGET' and int(k)==witness.bit_count()==len(points)
                    assert witness in free and witness.bit_count()>=seed.bit_count()+goal
                    assert (seed&~witness).bit_count()<=r
                trials+=1
print(f'Checked {trials} near-witness decisions, including every returned witness.')
