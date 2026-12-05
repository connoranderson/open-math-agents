"""Verify, using only integer and rational arithmetic, two consecutive hull-layer bounds."""
from fractions import Fraction
from math import ceil,comb
from pathlib import Path
import json
from verify_hull import class_cost

def caps(h,q):
    inner=57-h-q
    out=[]
    for k in range(1,(h-1)//2+1):
        candidates=[27*h, k*(112-h+q*(h-3))-1, h*q+(112-2*q-h)*k]
        if k==1:
            candidates.append(55*h-((h-2)+2*inner+q)-1)
        out.append(min(candidates))
    return out

def shell(h,q,weights):
    cap=caps(h,q)
    lost=27*h*len(cap)-sum(cap)
    raw=weights.get(str(h)+','+str(q),[])
    alpha=dict((k,Fraction(x,1000)) for k,x in raw if x>0)
    beta=dict((k,Fraction(-x,1000)) for k,x in raw if x<0)
    def dual(m):
        return sum(v*min(k,m) for k,v in alpha.items())-sum(v*max(m+k-56,0) for k,v in beta.items())
    lam=min((m*class_cost(m)-dual(m))/m for m in range(1,57))
    assert all(k in range(1,len(cap)+1) for k in (*alpha,*beta))
    cumulative=lambda k:sum(cap[:k])
    return lost, max(0,sum(v*(55*h*k-cumulative(k)) for k,v in alpha.items())-
                       sum(v*cumulative(k) for k,v in beta.items())+1540*h*lam)

def floor(h,j,w):
    a,ac=shell(h,0,w)
    b,bc=shell(j,h,w)
    return ceil(comb(57,5)-(11094*(43092-a-b)+25500*comb(57,3))/Fraction(290)+(ac+bc)/870)

if __name__=='__main__':
    weights=json.loads(Path(__file__).with_name('layers_dual.json').read_text())
    for h in range(3,15):
        success=[(j,floor(h,j,weights)) for j in range(3,58-h)]
        j0=next(j for j,R in success if R>0)
        assert all(R>0 for j,R in success if j>=j0)
        print(f'{h:2} outer vertices, at least {j0:2} on next hull: {min(R for j,R in success if j>=j0):6} rainbow fives.')
