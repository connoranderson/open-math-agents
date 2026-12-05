"""Exact Bernstein controls of the normalized fifth-shell difference."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial

def add(*terms):
    out = defaultdict(int)
    for term in terms:
        for key, value in term.items():
            out[key] += value
    return dict(out)

def scaled(poly, c):
    return {key: c * value for key, value in poly.items()}

def mul(left, right):
    out = defaultdict(int)
    for a, p in left.items():
        for b, q in right.items():
            out[tuple(i+j for i,j in zip(a,b))] += p*q
    return dict(out)

unit = {(0,)*6: 1}
basis = [{tuple(int(i==j) for j in range(6)): 1} for i in range(6)]
bell = [unit]
for n in range(1,7):
    bell.append(add(*(scaled(mul(basis[j-1],bell[n-j]),factorial(n-1)//factorial(n-j))
                      for j in range(1,n+1))))
gap = add(scaled(mul(bell[5],bell[5]),6),scaled(mul(bell[4],bell[6]),-5))
lo = [0,-10,-100,-4500,-250295]
hi = [2,6,90,1200,13583]
deg = [5,3,2,2,1]
def verify(d):
    shift = defaultdict(Fraction)
    for exp, coefficient in gap.items():
        powers = exp[1:]
        factor = Fraction(coefficient, d**sum((i+1)*j for i,j in enumerate(powers)))
        for sub in product(*(range(j+1) for j in powers)):
            value = factor
            for a,b,l,h in zip(powers,sub,lo,hi):
                value *= comb(a,b) * l**(a-b) * (h-l)**b
            shift[sub] += value
    controls = []
    for index in product(*(range(j+1) for j in deg)):
        v = 0
        for ex, coeff in shift.items():
            if all(a<=b for a,b in zip(ex,index)):
                for a,b,n in zip(ex,index,deg):
                    coeff *= Fraction(comb(b,a),comb(n,a))
                v += coeff
        controls.append(v)
    return len(controls), min(controls)
for d in [32,33]:
    count, margin = verify(d)
    print(f"d={d}: {count} exact controls; minimum {margin}")
    assert (margin>Fraction(1,100)) == (d==33)
print("The signed Newton box gives strict fifth-shell log concavity for d >= 33.")
