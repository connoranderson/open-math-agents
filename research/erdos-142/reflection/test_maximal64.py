"""Exhaustively compare the maximal-core restrictions with small integer sets."""
from itertools import combinations

def free(points):
    if not points:return True
    return all(any(a+i*d not in points for i in range(1,5))
               for a in points for d in range(1,(max(points)-a)//4+1))

cases=0
for n in range(6,19):
    for mask in range(1,1<<(n//2)):
        left={i+1 for i in range(n//2) if mask>>i&1}
        C=left|{n+1-i for i in left}
        if not free(C):continue
        if any(free(C|{i,n+1-i}) for i in set(range(1,n//2+1))-left):continue
        radii={abs(2*x-(n+1)) for x in C}
        for D in (n-1,n):
            lo,hi=max(C)-D,min(C)+D
            extras=[x for x in range(lo,hi+1) if x not in C and 2*x!=n+1 and free(C|{x})]
            for count in range(1,4):
                for added in combinations(extras,count):
                    A=C|set(added)
                    if max(A)-min(A)>D or not free(A):continue
                    inner=[abs(2*x-(n+1)) for x in added if 1<=x<=n]
                    assert len(inner)==len(set(inner))
                    assert len(inner)>=count-max(0,1-lo)
                    flags={u for u in range(1,max(radii)//5+1)
                           if 5*u in radii and ((u in radii)!=(3*u in radii))}
                    assert len(flags)>=len(inner)
                    for r in inner:
                        assert (3*r in radii and 5*r in radii) or (r%3==0 and r//3 in radii and 5*(r//3) in radii)
                    cases+=1
print('validated',cases,'small maximal-core extensions')
