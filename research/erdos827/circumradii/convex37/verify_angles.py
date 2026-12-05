"""Verify directed star turns and every paired angular increment on exact examples."""
from fractions import Fraction
from itertools import combinations
from cycle_examples import det, hull, sq

def vec(a,b):
    return (b[0]-a[0],b[1]-a[1])

def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

def upper(v):
    return v[1]>0 or (v[1]==0 and v[0]>0)

def directed_weight(a,p,q):
    v,w=vec(a,p),vec(a,q)
    x,y=dot(v,w),cross(v,w)
    assert y
    return (x,y) if y>0 else (-x,-y)

def check(P):
    X=hull(P)
    n=len(X)
    assert n==len(P)
    for k in range(1,(n-1)//2+1):
        dirs=[vec(X[i],X[(i+k)%n]) for i in range(n)]
        # A positive turn smaller than pi wraps past the +x ray precisely when
        # it starts in the lower and ends in the upper half-circle [0,pi).
        assert all(cross(dirs[(i-k)%n],dirs[i])>0 for i in range(n))
        assert sum(not upper(dirs[(i-k)%n]) and upper(dirs[i]) for i in range(n))==k
        e=0
        for i,p in enumerate(X):
            q=X[(i+k)%n]
            at_radius={}
            for a in X:
                if a in (p,q):
                    continue
                r=Fraction(sq(a,p)*sq(p,q)*sq(q,a),4*det(a,p,q)**2)
                at_radius.setdefault(r,[]).append(directed_weight(a,p,q))
            assert max(map(len,at_radius.values()))<=2
            for row in at_radius.values():
                if len(row)==2:
                    (x,y),(z,w)=row
                    assert x*w+y*z==0 and x*z-y*w<0
                    e+=1
        assert e<(n-2)*k
    return n

if __name__=="__main__":
    examples=[
        [(-2,0),(2,0),(1,3),(1,-3),(-2,-1)],
        [(0,0),(-17,-7),(-25,5),(-8,-12),(17,-17),(7,-17)],
        [(0,0),(-8,0),(-1,7),(7,7),(4,8),(-5,5),(-9,-3)],
        [(i,i*i) for i in range(1,38)],
    ]
    print("Exact angular-pair and winding checks passed on polygon sizes",
          ", ".join(str(check(P)) for P in examples)+".")
