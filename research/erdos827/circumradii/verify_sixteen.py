"""Verify all 4,368 five-subsets of the signed hyperbola example.
Use the relations u^4=10u^2-5 and r^2=2, for u=sqrt(5+2sqrt(5)), r=sqrt(2).
The radius label uses its factored form (xy+1)(xz+1)(yz+1)/(xyz).
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

class Element(tuple):
    def __add__(a,b):
        return Element(x+y for x,y in zip(a,b))
    def __sub__(a,b):
        return Element(x-y for x,y in zip(a,b))
    def __mul__(a,b):
        c=[[Q(0) for power in range(7)] for parity in range(2)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                parity=(i//4+j//4)%2
                c[parity][i%4+j%4]+=x*y*(2 if min(i,j)>=4 else 1)
        for row in c:
            for n in (6,5,4):
                row[n-2]+=10*row[n]
                row[n-4]-=5*row[n]
        return Element(c[0][:4]+c[1][:4])
def mon(degree):
    return Element(Q(i==degree) for i in range(8))

one,u,r=mon(0),mon(1),mon(4)
two=one+one
three=two+one
five=three+two
sqrt5=Element(t/2 for t in u*u-five)
assert sqrt5*sqrt5==five
tau=[one,three,sqrt5-two,sqrt5+two]
cosh=[r,r*sqrt5,r*u*(sqrt5-two),r*u]
low=[c-t for t,c in zip(tau,cosh)]
high=[c+t for t,c in zip(tau,cosh)]
assert all(x*y==one for x,y in zip(low,high))
x=low+high
assert len(set(x))==8
inv=high+low
def radius(i,j,k):
    a,b,c=x[i],x[j],x[k]
    return (one+a*b)*(one+a*c)*(one+b*c)*inv[i]*inv[j]*inv[k]
labels={ids:radius(*(i%8 for i in ids)) for ids in combinations(range(16),3)}
for n in (8,16):
    histogram=Counter(len({labels[t] for t in combinations(y,3)}) for y in combinations(range(n),5))
    assert max(histogram)<10
    print(n,'points:',sum(histogram.values()),'five-subsets;',sorted(histogram.items()))
