from convex_six_verify import *
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import gcd,lcm
from functools import reduce
Ci=np.array(C);Si=np.array(S)
def nums(vec):
 vals=[Fraction(float(x)).limit_denominator(10**6)for x in vec];d=reduce(lcm,[v.denominator for v in vals],1)
 return [int(v*d)for v in vals],d
def prove(ix):
 a=np.array([W[i][j]for i,j in ix]);rs=np.linalg.lstsq(a.T,Ci.T,rcond=1e-10)[0]
 for k,v in enumerate(np.amax(abs(a.T@rs-Ci.T),axis=0)):
  if v<1e-8:
   u,den=nums(rs[:,k]);p=['c',k,u,den]
   if certok(ix,p):return p
 eq=np.vstack([np.c_[Si.T,-a.T],np.r_[np.ones(len(S)),np.zeros(len(a))]])
 z=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=[0]*nn+[1],bounds=[(0,None)]*len(S)+[(None,None)]*len(a),method='highs')
 if not z.success:raise ValueError(ix)
 v,_=nums(z.x);p=['s',0,v[len(S):],v[:len(S)]]
 if not certok(ix,p):raise ValueError((ix,p))
 return p
masks,vs=exceptional();print('building',masks,len(vs),flush=True)
cert={key(ix):prove(ix)for ix in sorted(vs)}
Path('convex_six_exclusions.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
