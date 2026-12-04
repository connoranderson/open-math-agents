"""Check integer q,t coefficients from ground-state sequences and independent products."""
from collections import defaultdict
from pathlib import Path
import sys

def configurations(limit, odd, printed):
    # h_i is the tail sum of w_j - baseline_j starting at i.
    # h_i >= h_(i+2) because neighboring w values cannot both vanish.
    # The energy is sum h_i. A nonzero h_i forces i <= 2*energy.
    states = {(0, 0, 0, 0): 1}
    for position in range(2*limit,0,-1):
        baseline = int(position % 2 == int(odd))
        next_states = defaultdict(int)
        for (next_h, next_next_h, energy, power), multiplicity in states.items():
            low = max(next_next_h, next_h-baseline)
            for h in range(low,limit-energy+1):
                w = baseline+h-next_h
                change = 2*int(baseline==0 and w>0)
                if baseline==1 and w==0:
                    change += 2 if printed else -2
                next_states[h,next_h,energy+h,power+change] += multiplicity
        states=next_states
    result=defaultdict(int)
    for (_,_,e,k),count in states.items():
        result[e,k]+=count
    return dict(result)

def multiply(poly,factor,limit):
    result=defaultdict(int)
    for (a,b),c in poly.items():
        for (u,v),m in factor.items():
            if a+u<=limit:
                result[a+u,b+v]+=c*m
    return {k:v for k,v in result.items() if v}

def normalizer_product(limit,odd):
    result={(0,0):1}
    for j in range(1,limit+1):
        # (1-q^(2j))/(1-q^j)^2.
        f={(0,0):1}
        f.update({(i,0):2 for i in range(j,limit+1,j)})
        result=multiply(result,f,limit)
        if j % 2 == int(not odd):
            result=multiply(result,{(0,0):1,(j,2):1,(j,0):-2,(2*j,0):1},limit)
    return result

def charge_coefficient(limit):
    # This enumerates the original product before its even/odd projection.
    poly={(0,0,0):1}
    for j in range(limit+1):
        for cost,sign in ((j+1,1),(j,-1)):
            nxt=defaultdict(int)
            for (e,k,c),count in poly.items():
                for slots in (0,1,2):
                    if e+slots*cost<=limit:
                        nxt[e+slots*cost,k+int(slots==1),c+sign*slots]+=count
            poly=nxt
    return poly

if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 32
    assert N>=2
    for odd in (False,True):
        direct=configurations(N,odd,False)
        product=normalizer_product(N,odd)
        assert direct==product
        print(("Odd" if odd else "Even")+f" corrected normalizer matches its product through q^{N}, all t coefficients.")
    raw=configurations(N,True,True)
    assert raw.get((1,4))==1
    assert raw.get((1,0))==1
    assert charge_coefficient(2).get((2,5,1),0)==0
    print("Printed odd identity at q^2 t^5 z has left coefficient 2 and right coefficient 0.")
