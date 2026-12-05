"""Exact, dependency-free checks for the convex-49 argument and the gap example."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def circle_table(n):
    # Invert the deletion identity, with the empty-circle triangulation count as base.
    row=[1]
    for size in range(4,n+1):
        current=[size-2]
        for j, entry in enumerate(row):
            quotient,remainder=divmod(size*entry-(size-3-j)*current[-1],j+1)
            assert remainder==0 and quotient>=0
            current.append(quotient)
        row=current
    assert row==[(j+1)*(n-2-j) for j in range(n-2)]
    # Independent count of incidences between empty triangles and s-subsets.
    for s in range(3,n+1):
        assert sum(c*comb(n-3-j,s-3) for j,c in enumerate(row))==comb(n,s)*(s-2)
    return row


def geometric_circle_check():
    # Strictly convex rational samples on one branch of a parabola. Because the
    # abscissae are positive, no four can solve a circle's quartic in x, whose
    # cubic coefficient is zero. We still check every open-disk comparison.
    for xs in (range(1,11), (1,2,4,7,8,12,19,25,27)):
        X=[(x,x*x) for x in xs]
        row=[0]*(len(X)-2)
        for i,j,k in combinations(range(len(X)),3):
            a,b,c=(X[d] for d in (i,j,k))
            A=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
            assert A>0
            norm=lambda p:sum(x*x for x in p)
            u,v=norm(b)-norm(a),norm(c)-norm(a)
            # Twice the signed area times the circumcenter coordinates.
            ox=u*(c[1]-a[1])-v*(b[1]-a[1])
            oy=v*(b[0]-a[0])-u*(c[0]-a[0])
            power=lambda p:(2*A*p[0]-ox)**2+(2*A*p[1]-oy)**2
            rr=power(a)
            assert power(b)==rr==power(c)
            rest=[power(p)-rr for h,p in enumerate(X) if h not in (i,j,k)]
            assert all(rest)
            row[sum(v<0 for v in rest)]+=1
        assert row==circle_table(len(X))

def convex_49():
    n=49
    N=n-1
    ell=22
    circles=circle_table(n)
    levels=[sum((2+Fraction(K-j,N-j))*circles[j] for j in range(K))
            for K in range(ell+1)]
    extra=(N-ell+1)*levels[ell]+2*sum(levels[:ell])
    collapsed=sum((2*N+3*ell-5*j-2)*circles[j] for j in range(ell))
    assert extra==collapsed
    for m in range(N+1):
        hinge=lambda K:max(0,K+m-N)
        upper=(N-ell-1)*m+(N-ell+1)*hinge(ell)+2*sum(hinge(K) for K in range(ell))
        assert m*(m-1)<=upper
    twiceL=(N-ell-1)*n*comb(N,2)+extra
    E=sum(n*min((n-2)//2, 2*k-1) for k in range(1,(n+1)//2))
    T=comb(n,3)
    Y=comb(n,5)
    good=Y-(Fraction(twiceL,2)+7*T+Fraction(163,5)*E)
    assert (E,twiceL,good)==(20580,2168630,22693)
    print(f'Convex 49: E <= {E}; L <= {twiceL//2}; rainbow fives >= {good}.')


def gap():
    pts=[(-2,0),(2,0),(1,3),(1,-3),(4,5)]
    def det(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def d2(a,b):
        return sum((x-y)**2 for x,y in zip(a,b))
    radius={}
    for tr in combinations(range(5),3):
        a,b,c=(pts[i] for i in tr)
        twice_area=det(a,b,c)
        assert twice_area
        # Solve the two perpendicular-bisector equations.
        u,v=(d2(p,(0,0))-d2(a,(0,0)) for p in (b,c))
        center=(Fraction(u*(c[1]-a[1])-v*(b[1]-a[1]),2*twice_area),
                Fraction(v*(b[0]-a[0])-u*(c[0]-a[0]),2*twice_area))
        radius[tr]=d2(a,center)
        assert all(d2(p,center)==radius[tr] for p in (b,c))
        assert radius[tr]==Fraction(prod(d2(pts[i],pts[j]) for i,j in combinations(tr,2)),
                                    4*twice_area**2)
        assert all(d2(pts[i],center)!=radius[tr] for i in range(5) if i not in tr)
    equal=[(a,b) for a,b in combinations(radius,2) if radius[a]==radius[b]]
    assert equal==[((0,1,2),(0,1,3))] and radius[(0,1,2)]==5
    print('Gap example: all ten triangles nondegenerate; no four concyclic; sole repeat ABC/ABD, R²=5.')


if __name__=='__main__':
    geometric_circle_check()
    convex_49()
    gap()
