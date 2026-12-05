"""Verify the rational linear certificates for convex direction witnesses.

The final coordinate denotes pi. All strict rows have a positive dot product
with the lifted directions of cyclically ordered points of a convex polygon.
Witness rows vanish and a cyclic row cannot vanish in general position.
"""
import json
from itertools import combinations,product
from pathlib import Path
N=5
edges=list(combinations(range(N),2)); faces=list(combinations(range(N),4))
def difference(b,c,a,d):
 z=[0]*(len(edges)+1);z[edges.index(tuple(sorted((b,c))))]+=1;z[edges.index(tuple(sorted((a,d))))]-=1
 return tuple(z)
def plus(a,b,v=1):return tuple(x+v*y for x,y in zip(a,b))
def geometry():
 witness=[];cyc=[];strict=[]
 for Q in faces:
  group=[]
  for a,b in combinations(Q,2):
   c,d=[j for j in Q if j not in [a,b]];u=difference(b,c,a,c);v=difference(b,d,a,d)
   group.append(plus(u,v)[:-1]+(-1,));cyc.append(plus(u,v,-1))
  witness.append(group)
 for a,b,c in combinations(range(N),3):
  strict.extend([difference(a,c,a,b),difference(b,c,a,c),difference(a,b,b,c)[:-1]+(1,)])
 return witness,cyc,strict
W,C,S=geometry()
def visit(p,proof):
 if p=='':seq=()
 else:seq=tuple(int(i) for i in p)
 wr=[W[i][j]for i,j in enumerate(seq)if j<6]
 kind,ix,A,B=proof
 if len(A)!=len(wr):return False
 rhs=[sum(a*f[i]for a,f in zip(A,wr)) for i in range(11)]
 if kind=='c':
  return 0<=ix<len(C) and B>0 and all(v==B*q for v,q in zip(rhs,C[ix]))
 if kind=='s':
  return len(B)==len(S)and min(B)>=0 and max(B)>0 and all(rhs[i]==sum(a*f[i]for a,f in zip(B,S))for i in range(11))
 return False
def main():
 data=json.loads(Path(__file__).with_name('convex_witnesses.json').read_text())
 assert all(visit(p,c)for p,c in data.items())
 for seq in product(range(6),repeat=5):
  s=''.join(map(str,seq));assert any(s[:j]in data for j in range(6)),s
 print(f'Every one of the 7,776 assignments ends at an exact contradiction ({len(data)} certificate rows).')
if __name__=='__main__':main()
