"""Necessary signed rhombus-direction conditions on a closed radius component."""
from collections import Counter,defaultdict
from pathlib import Path
import json,re
from itertools import combinations
def analyze(F,n,*,boundary=False):
 adj=defaultdict(list);inc={};inn=defaultdict(list)
 for i,face in enumerate(F):
  for j in face:inc[i,j]=len(inc);inn[j].append(i)
  for a,b in combinations(face,2):adj[a,b].append(i)
 m=len(inc);p=list(range(m));sg=[1]*m
 def find(a):
  if p[a]!=a:
   pa=p[a];p[a],u=find(pa);sg[a]*=u
  return p[a],sg[a]
 def opposite(a,b):
  x,j=find(a);y,k=find(b)
  if x==y:return j==-k
  p[y]=x;sg[y]=-j*k;return True
 for (a,b),fs in adj.items():
  if boundary and len(fs)==1:continue
  assert len(fs)==2
  i,j=fs
  for u,v in [(a,b),(b,a)]:
   if not opposite(inc[i,u],inc[j,v]):return 'opposite',()
 def tup(i,j):return find(inc[i,j])
 for i,q in enumerate(F):
  for a,b in combinations(q,2):
   e,es=tup(i,a);f,fs=tup(i,b)
   if e==f and (es==fs or not boundary or max(a,b)>2):return 'face',()
 for j,fs in inn.items():
  if len({tup(i,j)for i in fs})!=len(fs):return 'point',()
 # A quadrilateral ruled out by 4 cocircular sites if a center is forced to see four
 roots=sorted({find(k)[0]for k in range(m)});rmap={r:i for i,r in enumerate(roots)}
 R=[[rmap[tup(i,j)[0]]*2+(tup(i,j)[1]<0)for j in q]for i,q in enumerate(F)]
 return 'pass',R
