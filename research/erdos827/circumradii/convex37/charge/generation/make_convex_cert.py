from convex_proof import *
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from math import lcm,gcd
from functools import reduce
from collections import Counter
import sys
def ints(x):
 f=[Fraction(float(v)).limit_denominator(100000) for v in x]
 den=reduce(lcm,[a.denominator for a in f],1);nums=[int(a*den)for a in f]
 g=reduce(gcd,nums,den);return [a//g for a in nums],den//g
Ci=np.array(C);Si=np.array(S)
def cert(seq):
 A=[W[i][j]for i,j in enumerate(seq) if j<6]
 if not A:return None
 a=np.asarray(A)
 sol=np.linalg.lstsq(a.T,Ci.T,rcond=1e-10)[0]
 residual=(a.T@sol-Ci.T)
 for i in range(len(Ci)):
  if np.max(np.abs(residual[:,i]))>1e-8:continue
  u,v=ints(sol[:,i]);out=['c',i,u,v]
  if visit(''.join(map(str,seq)),out):return out
 eq=np.vstack([np.concatenate([Si.T,-a.T],axis=1),np.r_[np.ones(len(S)),np.zeros(len(A))]])
 r=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=[0]*11+[1],bounds=[(0,None)]*len(S)+[(None,None)]*len(A),method='highs')
 if not r.success:return None
 nums,_=ints(r.x);proof=['s',0,nums[len(S):],nums[:len(S)]]
 if not visit(''.join(map(str,seq)),proof):raise ValueError((seq,r.x))
 return proof
def solve(maxabs):
 counters=Counter();proofs={};open_=[]
 def rec(seq):
  p=cert(seq)
  if p:proofs[''.join(map(str,seq))]=p;return
  if len(seq)==5:
   open_.append(seq);return
  for i in range(7 if seq.count(6)<maxabs else 6):rec(seq+(i,))
 rec(())
 return proofs,open_
if __name__=='__main__':
 m=int(sys.argv[1])if len(sys.argv)>1 else 0;proof,valid=solve(m)
 if not m:
  Path('convex_witnesses.json').write_text(json.dumps(proof,separators=(',',':'))+'\n')
  print('proofs',len(proof),'survivors',len(valid),flush=True)
 else:
  Path('convex_four_exclusions.json').write_text(json.dumps(proof,separators=(',',':'))+'\n')
  print('4-witness survivors',len(valid))
  def orbit(v):
   out=[]
   for d,o in product([1,-1],range(5)):
    p=lambda x:(d*x+o)%5
    z={tuple(sorted(map(p,f))):None if j==6 else tuple(sorted(map(p,list(combinations(f,2))[j])))for j,f in zip(v,faces)}
    out.append(tuple(6 if z[f] is None else list(combinations(f,2)).index(z[f]) for f in faces))
   return min(out)
  shapes=Counter(orbit(v) for v in valid)
  Path('convex_four_survivors.json').write_text(json.dumps([list(k)+[v]for k,v in sorted(shapes.items())])+'\n')
  print(shapes)
