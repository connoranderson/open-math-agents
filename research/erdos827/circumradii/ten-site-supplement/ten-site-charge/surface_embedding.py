from collections import Counter,defaultdict,deque
from pathlib import Path
import json
from itertools import combinations
from fractions import Fraction as F
def analyze(fs,rs,return_axes=False):
 g=max(v//2 for r in rs for v in r)+1;n=max(max(q)for q in fs)+1;adj=defaultdict(list);t=[None]*n
 def vec(x):return tuple((1 if v==x//2 else 0)*(1 if x%2==0 else -1)for v in range(g))
 def sub(u,v):return tuple(a-b for a,b in zip(u,v))
 def add(u,v):return tuple(a+b for a,b in zip(u,v))
 def zero():return (0,)*g
 for f,r in zip(fs,rs):
  for a,b in combinations(range(3),2):
   u,v=f[a],f[b];d=sub(vec(r[a]),vec(r[b]));adj[u].append((v,d));adj[v].append((u,sub(zero(),d)))
 t[0]=zero();q=deque([0]);eq=set()
 while q:
  u=q.popleft()
  for v,d in adj[u]:
   h=add(t[u],d)
   if t[v] is None:t[v]=h;q.append(v)
   elif t[v]!=h:eq.add(tuple(map(F,sub(t[v],h))))
 red=[]
 for z in sorted(eq):
  z=list(z)
  for k,w in red:z=[a-z[k]*b for a,b in zip(z,w)]
  k=next((i for i,v in enumerate(z)if v),None)
  if k is not None:red.append((k,[a/z[k]for a in z]))
 def norm(z):
  z=list(map(F,z))
  for k,w in red:z=[a-z[k]*b for a,b in zip(z,w)]
  return tuple(z)
 t=[norm(z)for z in t]
 distinct=len(set(t))==n
 par=set();col=False
 for a,b,c in combinations(range(n),3):
  u=sub(t[a],t[b]);v=sub(t[a],t[c])
  if all(u[i]*v[j]==u[j]*v[i]for i,j in combinations(range(g),2)):col=True
 for p in combinations(range(n),4):
  for b in p[1:]:
   c,d=[v for v in p if v not in (p[0],b)]
   if add(t[p[0]],t[b])==add(t[c],t[d]):par.add(p)
 # face coordinates O=z_a+v_{fa}; prohibit forced four co-circular sites from other equal incidence axes
 axes={norm(vec(j))for j in range(2*g)}
 cc=[add(t[f[0]],norm(vec(r[0])))for f,r in zip(fs,rs)]
 crowded=any(sum(sub(o,p)in axes for p in t)>=4 for o in cc)
 axesok=(len(axes)==2*g and zero()not in axes)
 result=(g,len(red),distinct,not col,not crowded,axesok,par,t)
 return result+(axes,) if return_axes else result
