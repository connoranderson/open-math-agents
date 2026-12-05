"""Exact scalar certificates for the convex 37-, 38-, 39-, and 40-point theorems."""
from fractions import Fraction
from math import comb

def bounds(n):
    N = n - 1
    half = N // 2
    chord = [min((n-2)*j-1, n*((n-2)//2)) for j in range(1,half+1)]
    E = sum(chord) + (n//2*((n-2)//2) if n%2==0 else 0)
    area = n*comb(N,2)
    def cap(k):
        if 2*k <= N:
            return area-n*k*(n-2)+sum(chord[:k])
        return sum(chord[:N-k])
    return E,cap

def moment(n):
    E,cap = bounds(n)
    N=n-1
    if n==37:
        w=[0]+[2 if k in (21,27) else 0 if 22<=k<=26 else 1 for k in range(1,N)]
        target=lambda m:comb(m,2)-max(0,3*m-2*N)
    else:
        w=[0]+[1]*(N-1)
        target=lambda m:comb(m,2)
    for m in range(N+1):
        assert target(m) <= sum(c*max(0,m-k) for k,c in enumerate(w))
    return E,sum(c*cap(k) for k,c in enumerate(w))

def verify():
    assert moment(37)==(5967,263612)
    t,Y=comb(37,3),comb(37,5)
    E,score=moment(37)
    # Testing each D also handles varying E because D<=E and the term is -2E.
    best=Y
    at=None
    for D in range(E+1):
        M=max(0,(42*D-24*t+128)//129)
        G=(54*D+6*t-M)//2
        good=Y-G-score+2*D
        if good<best:
            best,at=good,(D,M,G)
    assert best==49 and at==(5967,498,184170)
    print(f"37: E <= {E}; L-covered <= {score}; at least {best} rainbow fives.")
    wanted={38:(6480,303354,6610),39:(7011,337782,23215),40:(7581,375060,43153)}
    for n in (38,39,40):
        E,L=moment(n)
        t=comb(n,3)
        shadow=(5*(n-4)-24)*E+12*t
        good=comb(n,5)-L+4*E-t-Fraction(shadow,5)
        got=(E,L,good.__ceil__())
        assert got==wanted[n],got
        print(f"{n}: E <= {E}; L <= {L}; at least {got[-1]} rainbow fives.")

if __name__=="__main__":
    verify()
