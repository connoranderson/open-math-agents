"""Integer-only verification of the unrestricted eight-magnitude counterexample."""
from itertools import combinations,product
from collections import Counter
# Index bits correspond to sqrt(2), sqrt(5), sqrt(10+4*sqrt(5)).
def basis(i,v=1):return tuple(v*int(i==j) for j in range(8))
def add(*a):return tuple(map(sum,zip(*a)))
def neg(a):return tuple(-x for x in a)
def mul(a,b):
 s=[0]*8
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   n=x*y*(2 if i&j&1 else 1)*(5 if i&j&2 else 1);k=i^j
   if i&j&4:
    s[k]+=10*n;s[k^2]+=4*n*(5 if k&2 else 1)
   else:s[k]+=n
 return tuple(s)
def reduceprod(es):
 t=basis(0)
 for e in es:t=mul(t,e)
 return t
one=basis(0);r=basis(1);s=basis(2);p=basis(4);ssm=add(s,basis(0,-2));even=[p,mul(r,s),r,mul(ssm,p)];odd=[add(s,basis(0,2)),basis(0,3),one,ssm]
V=[add(e,neg(o)) for e,o in zip(even,odd)]+[add(e,o) for e,o in zip(even[::-1],odd[::-1])]
assert all(mul(V[i],V[7-i])==one for i in range(8))
def H(a,b):return add(a,b)
def F(t):
 v=tuple(V[j] for j in t);inv=tuple(V[7-j] for j in t)
 return add(reduceprod(v),reduceprod(inv),*(H(a,b) for a,b in zip(v,inv)))
T=list(combinations(range(8),3));by={t:F(t) for t in T}
bad=[];dist=Counter()
for y in combinations(range(8),5):
 ts=list(combinations(y,3));dist[len({by[t] for t in ts})]+=1
 ww=next(((a,b) for a,b in combinations(ts,2) if by[a]==by[b]),None)
 assert ww is not None
 bad.append((y,ww))
print('56 triples yield',len(set(by.values())),'values. Five-set distribution:',sorted(dist.items()),'covered',len(bad))

# Distinct real outputs are separately checked by rational intervals. This
# avoids assuming linear independence of the eight formal basis elements.
from math import isqrt
D=10**20
def sqrt_bounds(lo,hi):
 return isqrt(lo*D),isqrt(hi*D)+1
def imul(x,y):
 return x[0]*y[0]//D,(x[1]*y[1]+D-1)//D
rr=sqrt_bounds(2*D,2*D);ss=sqrt_bounds(5*D,5*D);pp=sqrt_bounds(10*D+4*ss[0],10*D+4*ss[1])
ib=[(D,D),rr,ss,imul(rr,ss),pp,imul(rr,pp),imul(ss,pp),imul(imul(rr,ss),pp)]
def enclose(v):
 return sum(min(k*l,k*u) for k,(l,u) in zip(v,ib)),sum(max(k*l,k*u) for k,(l,u) in zip(v,ib))
ranges=sorted(enclose(v) for v in set(by.values()))
assert all(u<v for (_,u),(v,_) in zip(ranges,ranges[1:]))
print('Smallest separation of certified real F-value intervals exceeds',
      min(v-u for (_,u),(v,_) in zip(ranges,ranges[1:]))/D)
