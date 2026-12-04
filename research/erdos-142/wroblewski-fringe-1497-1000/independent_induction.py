"""Check the 1497/1000 induction without calling the finite-certificate reader."""
from math import comb

def count_digit_layer():
    # Two choices of sign for each of the charges 0, 1, 3, 6.
    n = 11
    count = 0
    for a in range(n+1):
        for b in range(n+1-a):
            for c in range(n+1-a-b):
                d = n-a-b-c
                if b+3*c+6*d == 26:
                    count += (2**n)*comb(n,a)*comb(n-a,b)*comb(n-a-b,c)
    return count

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    M=15**11
    d=count_digit_layer()
    b=438_483_383
    assert d==447_000_576 and M==8_649_755_859_375
    assert (b-1)**1497 < M**1000 <= b**1497
    # If s = ceil(n/d), then n >= (s-1)d + 1. The difference
    # between this smallest n and bs is s(d-b)-d+1, increasing with s.
    start=53*d
    assert 1 < b < d
    assert 52*(d-b)<d-1 <= 53*(d-b)
    first_q=54
    first_n=(first_q-1)*d+1
    assert first_n==start+1 and 1<=first_q<first_n
    print("Radix modulus",M,"charge-26 digits",d,"least admissible factor",b)
    print("Finite base needed through",start,"and certified through",69_995_130_880)
    print("At the induction boundary n =",first_n,"and s =",first_q,"the slack n-bs is",first_n-b*first_q)
    assert start<=69_995_130_880
