"""Exact checks for convex rainbow fives, using only Python's standard library."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from cycle_examples import check, det, hull, power4, sq

def numerical(n):
    N=n-1
    half=N//2
    cap=(n-2)//2
    layers=[n*min(cap,j) for j in range(1,half+1)]
    E=sum(layers)+(n//2*cap if n%2==0 else 0)
    cum=[sum(layers[:k]) for k in range(half+1)]
    mass=n*comb(N,2)
    # Each of the displayed tangent bounds is valid even for m<half.
    palette=[]
    for ell in range(half+1):
        for m in range(N+1):
            H=lambda k:max(0,m+k-N)
            assert 2*comb(m,2)<=(N-ell-1)*m+(N-ell+1)*H(ell)+2*sum(H(k) for k in range(ell))
        palette.append(((N-ell-1)*mass+(N-ell+1)*cum[ell]+2*sum(cum[:ell]))//2)
    L=min(palette)
    t=comb(n,3)
    G=min((n-4-Fraction(8*j,5))*E+Fraction(j*(j+1),5)*t for j in range(10))
    good=comb(n,5)-L-G+max(4*E-t,6*E-3*t,2*E)
    return E,L,good.__ceil__()

def check_windows(points):
    P=hull(points)
    n=len(P)
    assert n==len(points) and all(det(*p) for p in combinations(P,3))
    assert all(power4(*p) for p in combinations(P,4))
    collide=Counter()
    charges=Counter()
    for i,j in combinations(range(n),2):
        a,b=P[i],P[j]
        cands=defaultdict(list)
        for v,c in enumerate(P):
            if v in (i,j):
                continue
            rad=Fraction(sq(a,b)*sq(b,c)*sq(c,a),4*det(a,b,c)**2)
            cands[rad].append(v)
        k=min(j-i,n-(j-i))
        for vs in cands.values():
            assert len(vs)<=2
            if len(vs)<2:
                continue
            collide[k]+=1
            if 2*k==n:
                continue
            pay=[]
            for v in vs:
                c=P[v]
                dot=(a[0]-c[0])*(b[0]-c[0])+(a[1]-c[1])*(b[1]-c[1])
                inside=i<v<j if j-i==k else not i<v<j
                if (inside and dot>0) or (not inside and dot<0):
                    pay.append(v)
            assert len(pay)==1
            charges[pay[0],k]+=1
    assert all(count<=k for (_,k),count in charges.items())
    return sum(collide.values())

if __name__=="__main__":
    assert numerical(40)==(7980,406980,380)
    print("n=40: E <= 7,980; L <= 406,980; at least 380 rainbow quintets.")
    for r,z in ((13,[(-5,-12),(-12,5),(-13,0),(5,-12),(12,-5)]),
                (5,[(-4,-3),(-4,3),(3,4),(4,3),(0,5),(-5,0)])):
        k=len(z)
        assert check(k,r,z)
        P=[(0,0)]+[(x+u,y+v) for (x,y),(u,v) in zip(z,z[1:]+z[:1])]
        print(f"Convex link C{k} has circumradius {r}; {check_windows(P)} shared-edge collisions overall.")
    X=[(-2,0),(2,0),(1,3),(1,-3),(-2,-1)]
    assert check_windows(X)==1
    radii=[Fraction(sq(a,b)*sq(b,c)*sq(c,a),4*det(a,b,c)**2) for a,b,c in combinations(X,3)]
    assert radii[:2]==[5,5] and len(set(radii))==9
    print("Convex pentagon with sole collision ABC/ABD of squared radius 5 verified.")
