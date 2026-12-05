"""Pure integer verification of the 57-point outer-hull calculation."""
from fractions import Fraction
from math import comb, ceil

def penalty(d):
    return 116 * (comb(d, 2) + 15 - 5*d) - 54 * (d-5-(d == 6))

def class_cost(m):
    return min(penalty(d) + 435*max(0,55-m-d) for d in range(55))

def lower_bound(h):
    # Count losses only on spans 1 through 4, even when further spans help.
    dmax = 44208-118*h
    u,v,w = 56*h-111, 113*h-334, 171*h-669
    cost = Fraction(4350*u+4350*v+97794*w-6344*1540*h,5)
    return Fraction(870*comb(57,5)-3*(11094*dmax+25500*comb(57,3)),870)+cost/870

def main():
    assert all(penalty(d)>=0 for d in range(55))
    for m in range(57):
        c=class_cost(m)
        assert 4350*min(m,1)+4350*min(m,2)+97794*min(m,3)<=5*m*c+6344*m
        for d in range(55):
            u=min(54-d,max(0,m-1))
            if m>0:
                assert c<=penalty(d)+435*(54-d-u)
    for h in range(15,58):
        assert lower_bound(h)>=Fraction(1302674,725)
        assert sum(27*h-((112-h)*k-1) for k in range(1,5))==118*h-1116
    print("57 class certificates and 3,080 occupied-class/degree rows verified.")
    print("At h=15:",lower_bound(15),"⇒",ceil(lower_bound(15)),"rainbow fives.")
    print("All 43 hull sizes from 15 through 57 verified.")
if __name__=='__main__':
    main()
