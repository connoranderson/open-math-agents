"""Independently check quartic witnesses and small exact maxima."""
from collections import Counter
from itertools import combinations
from math import isqrt, comb
from pathlib import Path
import csv
p=Path(__file__).resolve().parent
rows=list(csv.DictReader((p/'grid512.csv').open()))
last=0
for i,row in enumerate(rows,1):
    n,goal,S,Q=[int(row[k]) for k in ('n','lines','sum','sum_squares')]
    assert n==i and goal>=last
    last=goal
    count=0
    for a in range(n):
        for b in range(a+1,n):
            t=S-a-b
            delta=2*(Q-a*a-b*b)-t*t
            if delta<=0:continue
            h=isqrt(delta)
            if h*h!=delta or (t+h)%2:continue
            c,d=(t-h)//2,(t+h)//2
            if b<c<d<n:
                count+=1
                # Every candidate shares the same monic quartic and gives its
                # own line via the other two elementary symmetric functions.
                if n<=24:
                    B=(S*S-Q)//2
                    slope=a*b*c+a*b*d+a*c*d+b*c*d
                    intercept=-a*b*c*d
                    hits=[x for x in range(n) if x**4-S*x**3+B*x*x==slope*x+intercept]
                    assert hits==[a,b,c,d]
    assert count==goal,(n,goal,count)
    if n<=40:
        census=Counter((a+b+c+d,a*a+b*b+c*c+d*d) for a,b,c,d in combinations(range(n),4))
        assert max(census.values(),default=0)==goal and sum(census.values())==comb(n,4)
assert len(rows)==512
print('Verified all 512 maximizing witnesses; independent complete enumeration through n=40.')
print('At n=512 the maximum is',last)
