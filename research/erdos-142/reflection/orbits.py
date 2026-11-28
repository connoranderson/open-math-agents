"""Produce SAT instances for the exact reflection-symmetric progression-free problem.
The only structural inputs are k, N, and the requested number of points."""
from pathlib import Path
import os, subprocess, sys
base=Path(os.environ.get('OUTPUT_DIR','.'))
base.mkdir(exist_ok=True,parents=True)
k,n,target,limit=map(int,sys.argv[1:5])
assert k>=2 and n>=1 and 0<=target<=n
solver=os.environ.get('CADICAL','cadical')
orbits=(n+1)//2
pairs=n//2
clauses=set()
next_var=orbits+1
def add(*terms):
    if any(t is True for t in terms):return
    vals=frozenset(t for t in terms if t is not False)
    if not any(-t in vals for t in vals):
        clauses.add(tuple(sorted(vals)))
def neg(x):
    return not x if type(x) is bool else -x
def orbit(a):return min(a,n+1-a)
for d in range(1,(n-1)//(k-1)+1):
    for a in range(1,n-(k-1)*d+1):
        add(*[-orbit(a+i*d) for i in range(k)])
# For an odd interval the central point witnesses the parity of the total size.
if n%2:add(orbits if target%2 else -orbits)
elif target%2:add()
# Prefix cardinality circuit over the paired orbits.
need=target//2
states={}
def atleast(i,t):
    if t<=0:return True
    if t>i:return False
    if t>need+1:return False
    if t<=need-pairs+i:return True
    return states[i,t]
for i in range(pairs+1):
    for t in range(max(1,need-pairs+i+1),min(i,need+1)+1):
        states[i,t]=next_var
        next_var+=1
for i in range(1,pairs+1):
    for t in range(1,min(i,need+1)+1):
        s,p,q=atleast(i,t),atleast(i-1,t),atleast(i-1,t-1)
        add(neg(p),s)
        add(-i,neg(q),s)
        add(neg(s),p,q)
        add(neg(s),p,i)
add(neg(atleast(pairs,need+1)))
path=base/f'orbit-{k}-{n}-{target}.cnf'
with path.open('w') as f:
    print('p cnf',next_var-1,len(clauses),file=f)
    for line in sorted(clauses):print(*line,0,file=f)
with path.with_suffix('.out').open('w') as f:
    proof=['--lrat','--no-binary'] if 'proof' in sys.argv[5:] else []
    tail=[path.with_suffix('.lrat')] if proof else []
    ret=subprocess.run([solver,'-q',*proof,'-t',str(limit),path,*tail],stdout=f)
if ret.returncode==10:
    positive={int(j) for l in path.with_suffix('.out').read_text().splitlines() if l.startswith('v ') for j in l[2:].split() if int(j)>0}
    points={a for a in range(1,n+1) if orbit(a) in positive}
    assert len(points)==target
    assert points=={n+1-a for a in points}
    assert not any(all(a+j*d in points for j in range(k)) for a in range(1,n+1) for d in range(1,(n-a)//(k-1)+1))
    print('points:',*sorted(points))
    print('mask (bit j for point j):',sum(1<<a for a in points))
print(path.name,ret.returncode)
if ret.returncode not in (10,20):sys.exit(1)
