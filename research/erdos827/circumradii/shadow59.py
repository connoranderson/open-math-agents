from itertools import combinations
from fractions import Fraction
t=list(combinations(range(9),3)); pos={s:i for i,s in enumerate(t)}
up=[]; parents=[]
for i,x in enumerate(t):
 p=[]
 for j in range(3):
  if x[j] and (not j or x[j-1]<x[j]-1):
   v=list(x);v[j]-=1;p.append(pos[tuple(v)])
 parents.append(sum(1<<j for j in p))
 up.append(sum(1<<j for j,y in enumerate(t) if j<i and len(set(x)&set(y))==2))
tet=[sum(1<<pos[s] for s in combinations(q,3)) for q in combinations(range(9),4)]
best=Fraction(100); num=0; opt=[]
def visit(i,mask,card,edges):
 global best,num,opt
 if i==84:
  num+=1
  if card==84 or sum(f&mask==f for f in tet)<18:return
  h=Fraction(18*card-2*edges,84-card)
  if h<best:best=h;opt=[(mask,card,edges)]
  elif h==best:opt.append((mask,card,edges))
  return
 visit(i+1,mask,card,edges)
 if mask&parents[i]==parents[i]:visit(i+1,mask|1<<i,card+1,edges+(mask&up[i]).bit_count())
visit(0,0,0,0)
print('shifted families',num,'optimum',best,'example',[(hex(m),n,e) for m,n,e in opt])
