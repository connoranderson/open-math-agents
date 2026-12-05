"""Pure integer verification of the local inequality used at order 37.

First verifies the classification of four-witness directions on five sites.
Then tests every one of 32768 poor-quartet families on six ordered sites.
Each proposed exceptional family is excluded by overlap consistency or an
integer linear direction certificate. All labels are checked explicitly.
"""
from itertools import combinations,product
from pathlib import Path
import json
from convex_proof import visit
N=6;L=list(combinations(range(N),4));P=list(combinations(range(N),5));lf=list(combinations(range(5),4))
edge=list(combinations(range(N),2));nn=len(edge)+1
def diff(b,c,a,d):
 r=[0]*nn;r[edge.index(tuple(sorted((b,c))))]+=1;r[edge.index(tuple(sorted((a,d))))]-=1;return r
W=[];C=[];S=[]
for q in L:
 ww=[]
 for a,b in combinations(q,2):
  c,d=[t for t in q if t not in (a,b)];u=diff(b,c,a,c);v=diff(b,d,a,d)
  ww.append([x+y for x,y in zip(u,v)][:-1]+[-1]);C.append([x-y for x,y in zip(u,v)])
 W.append(ww)
for a,b,c in combinations(range(N),3):
 q=diff(a,b,b,c);q[-1]=1;S.extend([diff(a,c,a,b),diff(b,c,a,c),q])
def four_options():
 proof=json.loads(Path(__file__).with_name('convex_four_exclusions.json').read_text());assert all(visit(p,v)for p,v in proof.items())
 options=[[]for _ in range(5)]
 for seq in product(range(7),repeat=5):
  if seq.count(6)>1:continue
  p=''.join(map(str,seq))
  if any(p[:i]in proof for i in range(6)):continue
  assert 6 in seq
  options[seq.index(6)].append(seq)
 assert sum(map(len,options))==190
 return options
def glue(clauses,out):
 if not clauses:
  yield tuple(sorted((k,j)for k,j in out.items()if j<6));return
 best=None
 for row,opts in clauses:
  z=[s for s in opts if all(out.get(k,v)==v for k,v in zip(row,s))]
  if not z:return
  if best is None or len(z)<len(best[1]):best=row,z
 row,z=best;other=[(r,v)for r,v in clauses if r!=row]
 for s in z:
  q=out.copy();q.update(zip(row,s));yield from glue(other,q)
def exceptional():
 opt=four_options();fids=[tuple(L.index(tuple(Q[i]for i in f))for f in lf)for Q in P]
 unique=set();masks=0
 for mask in range(1<<15):
  caps=[sum(mask>>j&1 for j in row)for row in fids];h=caps.count(4)
  if max(caps)>4:continue
  if h<4 or h==4 and sum(i in (2,3)for i in caps)>=2:continue
  masks+=1;clauses=[(row,opt[next(i for i,j in enumerate(row)if not mask>>j&1)])for row,k in zip(fids,caps)if k==4]
  unique.update(glue(clauses,{}))
 return masks,unique
def certok(ix,proof):
 wr=[W[i][j]for i,j in ix]
 kind,idx,coef,other=proof
 if len(coef)!=len(ix):return False
 v=[sum(a*f[i]for a,f in zip(coef,wr))for i in range(nn)]
 if kind=='c':return other>0 and 0<=idx<len(C) and all(a==other*b for a,b in zip(v,C[idx]))
 if kind=='s':return len(other)==len(S) and min(other)>=0 and max(other)>0 and all(v[i]==sum(a*f[i]for a,f in zip(other,S))for i in range(nn))
 return False
def key(ix):return ','.join(str(6*i+j)for i,j in ix)
def local_bound():
 for mask in range(1<<15):
  deg=[sum(mask>>i&1 for i,q in enumerate(L)if j not in q)for j in range(6)]
  h=deg.count(4)
  if max(deg)>4 or h>=5 or (h==4 and sum(k in (2,3)for k in deg)<2):continue
  middle=sum(mask.bit_count()-k for k in deg if k in (2,3))
  pairs=sum((mask>>i&1) and all(deg[j]==4 for j in range(6)if j not in Q)for i,Q in enumerate(L))
  assert 8*pairs<=3*middle,(mask,deg,pairs,middle)
if __name__=='__main__':
 masks,ix=exceptional();proof=json.loads(Path(__file__).with_name('convex_six_exclusions.json').read_text())
 assert all(certok(j,proof[key(j)])for j in ix)
 local_bound()
 print('Checked 32,768 six-site shadows,',masks,'exceptional masks,',len(ix),'consistent assignments and every local weight inequality.')
