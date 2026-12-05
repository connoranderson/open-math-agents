"""Check the rational intervals in the closest-pair Pasch construction."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod

def h(x):
    return x+1/x

def radius(a,b,c):
    return h(a*b*c)+h(a)+h(b)+h(c)

K=Q(1132625,1024)
assert radius(Q(1),Q(1,16),Q(1,64))==K
left,right=Q(8461,10),Q(4231,5)

def coefficients(m,y):
    # Coefficients in w of A y² − B y + C.
    return y*y+m*y, m*y*y-(K*m-m*m-1)*y+m, m*y+m*m

def values(cs,w):
    a,b,c=cs
    return a+b*w+c*w*w

def range_on_box(cs):
    a,b,c=cs
    linear=b+2*c*left
    width=right-left
    base=values(cs,left)
    return (base+min(0,linear*width)+min(0,c*width**2),
            base+max(0,linear*width)+max(0,c*width**2))

def root_box(m,lo,hi,interval=None):
    # Signs bracket the larger root, since the quadratic opens upward.
    if interval is None:
        assert range_on_box(coefficients(m,lo))[1]<0
        assert range_on_box(coefficients(m,hi))[0]>0
    else:
        assert values(coefficients(m,lo),interval)<0<values(coefficients(m,hi),interval)

root_box(1,254,255)
root_box(16,158,159)
root_box(1,Q(2543,10),255,left)
root_box(16,Q(1584,10),159,left)
root_box(1,254,Q(2543,10),right)
root_box(16,158,Q(1583,10),right)
assert radius(Q(2543,10),Q(1584,10),Q(1,64))>K
assert radius(Q(2543,10),Q(1583,10),Q(1,64))<K
L=list(map(Q,[1,Q(1,16),254,158,Q(1,64),1/right]))
H=list(map(Q,[1,Q(1,16),255,159,Q(1,64),1/left]))
SL=[Q(1),Q(1,4),Q(159,10),Q(25,2),Q(1,8),Q(34,1000)]
SH=[Q(1),Q(1,4),Q(16),Q(1262,100),Q(1,8),Q(35,1000)]
assert all(0<a and a*a<=b<=c<=d*d for a,b,c,d in zip(SL,L,H,SH))
assert all(H[i]<L[j] or H[j]<L[i] for i,j in combinations(range(6),2))
for t in combinations_with_replacement(range(6),4):
    if not any(t.count(i)>2 for i in set(t)):
        assert prod(H[i] for i in t)<1 or prod(L[i] for i in t)>1
sites=[]
for a,b in zip(SL,SH):
    sites.extend([((-b,-a),(-1/a,-1/b)),((a,b),(1/b,1/a))])
for i,j in combinations(range(12),2):
    if (i,j)==(0,1):
        continue
    assert any(max(sites[i][k][0]-sites[j][k][1],sites[j][k][0]-sites[i][k][1])>=3 for k in (0,1))
up=[i for i,s in enumerate(sites) if s[0][1]<s[1][0]]
down=[i for i,s in enumerate(sites) if s[1][1]<s[0][0]]
assert up==[3,4,6,9,11] and down==[2,5,7,8,10]
for i,j in combinations(range(6),2):
    assert H[i]+1/L[i]<L[j]+1/H[j] or H[j]+1/L[j]<L[i]+1/H[i]
pasch=[frozenset(v) for v in [(0,1,4),(0,2,5),(1,3,5),(2,3,4)]]
for Y in combinations(range(12),5):
    mags=[i//2 for i in Y]
    assert len(set(mags))<5 or sum(t<=set(mags) for t in pasch)>=2
print('Verified both IVT endpoint signs, all distance and circle exclusions, and all 792 five-site choices.')
