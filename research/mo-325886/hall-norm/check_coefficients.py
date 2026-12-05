"""Exact checks of the minor sum and the Euler-product coefficients."""
from fractions import Fraction as Q
from functools import cache
from math import comb, prod
import argparse

def partitions(n, ceiling=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if ceiling is None else ceiling), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,)+rest

@cache
def w(i):
    return Q(comb(2*i,i), 4**i)

@cache
def u(i):
    return Q(4*i+1,4)

@cache
def v(j):
    return Q(4*j+3,4)

def gram_weight(part):
    d=sum(a>k for k,a in enumerate(part))
    rows=tuple(part[k]-k-1 for k in range(d))
    cols=tuple(sum(a>k for a in part)-k-1 for k in range(d))
    a=tuple(u(i)**2 for i in rows)
    b=tuple(v(j)**2 for j in cols)
    row=prod(w(i)*u(i) for i in rows)
    col=prod((2*j+1)*w(j) for j in cols)
    da=prod(a[j]-a[i] for i in range(d) for j in range(i+1,d))
    db=prod(b[j]-b[i] for i in range(d) for j in range(i+1,d))
    den=prod(x-y for x in a for y in b)
    return Q(row*col*da*db,den)**2

def verify(nmax):
    sigma=[sum(k for k in range(1,n+1) if n%k==0) for n in range(nmax+1)]
    euler=[Q(1)]
    for n in range(1,nmax+1):
        euler.append(sum(sigma[j]*euler[n-j] for j in range(1,n+1))/(4*n))
    count=0
    for n in range(nmax+1):
        values=[gram_weight(p) for p in partitions(n)]
        assert sum(values)==euler[n], (n,sum(values),euler[n])
        count+=len(values)
    print(f"Exact agreement at every degree 0 through {nmax}; {count} partition weights checked.")
    print(f"Last coefficient: {euler[-1]}")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("degree",type=int,nargs="?",default=32)
    verify(parser.parse_args().degree)
