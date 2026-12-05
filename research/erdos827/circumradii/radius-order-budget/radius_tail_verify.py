"""Exact lower bounds on apical incidence costs for a 57-site set."""
from functools import lru_cache
from fractions import Fraction
from math import ceil, comb

def penalty(d):
    return 116 * (comb(d, 2) + 15 - 5*d) - 54 * (d-5-(d == 6))

@lru_cache(None)
def edge_cost(m, neighbors, longest):
    # After removing both endpoints and all known poor extenders, at least
    # 1+neighbors edges are unavailable.
    # Every induced forest of v vertices in paths of size at most longest
    # has at least ceil(v/longest) components.
    costs = []
    for d in range(55):
        v = 54-d
        components = (v+longest-1)//longest
        gap = max(components, v-(m-1-neighbors))
        costs.append(penalty(d)+435*gap)
    return min(costs)

def forest(m):
    best = None
    # A longest path has length ell in vertices. Every other path has no
    # more than min(ell,56-ell) vertices.
    for ell in range(2, min(56,m+1)+1):
        others = 56-ell
        outside_edges = m-(ell-1)
        if outside_edges > others-((others+ell-1)//ell):
            continue
        largest_other = min(ell,others)
        cost = outside_edges*edge_cost(m,0,ell)
        for j in range(1,ell):
            # Vertices immediately before and after the root are poor extenders.
            left,right = max(0,j-2),max(0,ell-j-2)
            longest = max(left,right,largest_other,1)
            neighbors = ell-2-max(0,left-1)-max(0,right-1)
            cost += edge_cost(m,neighbors,longest)
        best = cost if best is None else min(cost,best)
    return best

def early(m,L):
    def gap(d,k):
        v = 54-d
        no_cycles = v>0 and L<min(d+2,(v+3)//4)
        return max(0,55-m-d+k,int(no_cycles))
    c = [min(penalty(d)+435*gap(d,k) for d in range(55)) for k in range(3)]
    p = 56-m
    best = None
    for i in range(min(p,m)+1):
        # At most two singly adjacent root edges come from each nonisolated path
        # other than the i paths with just one edge.
        ends = min(m-i,2*(p-i))
        cost = i*c[0]+ends*c[1]+(m-i-ends)*c[2]
        best = cost if best is None else min(best,cost)
    return best

def main():
    top = {m:forest(m) for m in range(1,56)}
    print('Top forest bounds at m=1,2 and m>=3:',top[1],top[2],min(top[m]for m in range(3,56)))
    for L in (1,2):
        print('Further class with', L,'larger intersections, sizes 1 and >=2:',early(1,L),min(early(m,L) for m in range(2,57)))
    P=min(min(top[m]for m in range(3,56)),
          top[2]+min(early(m,2) for m in range(1,57)),
          top[1]+min(early(m,1) for m in range(2,57)),
          top[1]+early(1,1)+min(early(m,2) for m in range(1,57)))
    print('Uniform charge for each apex:',P)
    assert P == 41278
    t,Y = comb(57,3),comb(57,5)
    def bound(D):
        return Fraction(870*Y+57*P-3*(11094*D+25500*t),870)
    cutoff=(870*Y+57*P-3*25500*t-1)//(3*11094)
    print('Largest forced D cutoff:',cutoff,'and exact bound:',bound(cutoff))
    assert bound(cutoff)>0 and bound(cutoff+1)<=0

if __name__=='__main__':
    main()
