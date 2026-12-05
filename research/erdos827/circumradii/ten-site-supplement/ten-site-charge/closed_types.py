import json
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from math import gcd,lcm
from functools import reduce
from surface_embedding import analyze
def rels(z):
 N=len(z);g=len(z[0]);red=[];out=[]
 for i,v in enumerate(z):
  a=[F(1),*map(F,v)]+[int(i==j)for j in range(N)]
  for k,t in red:a=[p-a[k]*q for p,q in zip(a,t)]
  k=next((h for h in range(1+g)if a[h]),None)
  if k is not None:red.append((k,[p/a[k]for p in a]))
  else:
   l=a[1+g:];den=reduce(lcm,(F(t).denominator for t in l),1);u=[int(t*den)for t in l];g0=reduce(gcd,u);out.append([w//g0 for w in u])
 return out
seen=set();ls=[]
f=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]];ls.append([4,f,[],[]])
for f,r,par in json.loads(Path('closed_valid.json').read_text()):
 n=max(max(t)for t in f)+1;key=n,len(par)
 if key in seen:continue
 seen.add(key);z=analyze(f,r)[-1];rr=rels(z);print(n,len(f),'par',len(par),'affine relations',rr)
 ls.append([n,f,par,rr])
Path('closed_types.json').write_text(json.dumps(ls,separators=(',',':'))+'\n')

def cpp(x):
 if isinstance(x,list):return '{'+','.join(cpp(v)for v in x)+'}'
 return str(x)
P=['vector<Type> types={']
for n,f,par,rel in ls:P.append('Type{'+','.join(map(cpp,[n,f,rel]))+'},')
P.append('};');Path('types.inc').write_text('\n'.join(P))
