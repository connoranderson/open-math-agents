"""Exact rational verification of the fifth-shell Bell polynomial budget."""
from collections import defaultdict
from math import factorial,ceil
from fractions import Fraction
def add(*terms):
    out=defaultdict(int)
    for p in terms:
        for k,v in p.items():out[k]+=v
    return {k:v for k,v in out.items() if v}
def scale(p,c):return {k:c*v for k,v in p.items()}
def mul(p,q):
    out=defaultdict(int)
    for i,a in p.items():
        for j,b in q.items():out[tuple(x+y for x,y in zip(i,j))]+=a*b
    return dict(out)
const={(0,)*6:1};vars=[{tuple(int(i==j) for i in range(6)):1} for j in range(6)]
g=[const]
for i in range(1,7):
    g.append(add(*(scale(mul(vars[m-1],g[i-m]),factorial(i-1)//factorial(i-m)) for m in range(1,i+1))))
delta=add(scale(mul(g[5],g[5]),6),scale(mul(g[4],g[6]),-5))
def bound(c,d):
    ans=Fraction(0)
    for k,v in delta.items():
        if k[0]==10:continue
        term=Fraction(abs(v),d**(10-sum(k)))
        for i,e in enumerate(k):term*=c[i]**e
        ans+=term
    return ans
c=[1,3,16,200,660000,Fraction(6*56**6,31)]
assert len(delta)==29
for d in [339,340]:
    budget=bound(c,d)
    print(f'd={d}: {budget.numerator}/{budget.denominator} {"<" if budget<1 else ">="} 1')
assert bound(c,339)>=1 and bound(c,340)<1
print('28 error monomials; strict fifth-shell bound for every d >= 340.')
