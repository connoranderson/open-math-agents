#!/usr/bin/env python3
"""Reproduce the seven-point 3-AP rank-cut census using only Python's standard library.

Run `python3 VerifySeven.py` for the full N=212 classification and census.
`python3 VerifySeven.py --direct` also runs the slower independent prefix
search through N=212, counting every support of sizes 5, 6, 7 and 8.
Coordinates use [0,N-1], a translate of [1,N]. Python 3.9+.
"""
import argparse
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from math import gcd, lcm
from time import monotonic


def normalize(row, oriented=False):
    g = gcd(*row)
    if not g:
        return row
    if oriented and next(x for x in row if x) < 0:
        g = -g
    return tuple(x // g for x in row)


def eliminate(row, basis):
    for pivot, other in basis:
        if row[pivot]:
            a, b = other[pivot], row[pivot]
            row = normalize(tuple(a*x - b*y for x, y in zip(row, other)), True)
    return row


def extend_basis(basis, row):
    pivot = next(i for i, x in enumerate(row) if x)
    row = normalize(row, True)
    return tuple(sorted([(p, eliminate(v, [(pivot, row)])) for p, v in basis]
                        + [(pivot, row)]))


@cache
def feasible(forms):
    """Can all these rational linear forms be strictly positive?
    Fourier-Motzkin eliminates one free variable at a time. Multiplying
    each opposing pair by its positive leading magnitudes preserves strictness.
    """
    if any(not any(row) for row in forms):
        return False
    if not forms:
        return True
    def products(i):
        return sum(r[i] > 0 for r in forms) * sum(r[i] < 0 for r in forms)
    i = min(range(len(forms[0])), key=products)
    def delete(row):
        return row[:i] + row[i+1:]
    lower = [r for r in forms if r[i] > 0]
    upper = [r for r in forms if r[i] < 0]
    next_forms = {delete(r) for r in forms if r[i] == 0}
    for a in lower:
        for b in upper:
            next_forms.add(normalize(delete(tuple(a[i]*y - b[i]*x for x,y in zip(a,b)))))
    return feasible(tuple(sorted(next_forms)))


def positive_basis(basis, m):
    free = [i for i in range(m) if all(i != p for p, _ in basis)]
    forms = {tuple(int(i==j) for j in free) for i in free}
    for pivot, row in basis:
        assert row[pivot] > 0
        forms.add(normalize(tuple(-row[j] for j in free)))
    return feasible(tuple(sorted(forms)))


TRIPLES = list(combinations(range(7), 3))
GAP_ROWS = [tuple(int(i<=g<j) - int(j<=g<k) for g in range(6)) for i,j,k in TRIPLES]
FIVES = [tuple(i for i,t in enumerate(TRIPLES) if set(t)<=set(s))
         for s in combinations(range(7),5)]


def classify():
    """Seven-point specialization of the rational subspace branch search.
    A five-subset lacking a forced AP supplies exactly ten disjuncts; after
    row reduction, opposite signs are necessary in any surviving equation
    on positive gaps. Every recursive branch adds an independent equation.
    """
    leaves = set()
    @cache
    def visit(basis):
        if not positive_basis(basis, 6):
            return
        residual = [eliminate(r, basis) for r in GAP_ROWS]
        uncovered = [s for s in FIVES if all(any(residual[t]) for t in s)]
        if not uncovered:
            leaves.add(basis)
            return
        choices = min(({residual[t] for t in s if min(residual[t])<0<max(residual[t])}
                       for s in uncovered), key=len)
        for extra in choices:
            visit(extend_basis(basis, extra))
    visit(())
    return leaves


def recover(basis, free_values):
    """Recover integer positive adjacent gaps, or reject a nonintegral point."""
    free = [i for i in range(6) if all(i != p for p,_ in basis)]
    g = [0]*6
    for i, v in zip(free, free_values):
        g[i] = v
    for p, r in basis:
        num = -sum(r[i]*g[i] for i in free)
        if num <= 0 or num % r[p]:
            return None
        g[p] = num // r[p]
    return tuple(g)


def points(gaps):
    a = [0]
    for d in gaps:
        a.append(a[-1]+d)
    return tuple(a)


def ray(basis):
    scale=lcm(*(v[p] for p,v in basis))
    return normalize(recover(basis, [scale]))


def primitive(a):
    return normalize(a)


def reflect(a):
    return tuple(a[-1]-x for x in reversed(a))


def independent(s):
    return all(x+z != 2*y for x,y,z in combinations(s,3))


def edge_ids(a):
    return tuple(i for i,(x,y,z) in enumerate(TRIPLES) if a[x]+a[z]==2*a[y])


def matching(edges):
    """Identify the two disjoint triples and their three matched APs through one pivot."""
    from itertools import permutations
    e = {TRIPLES[i] for i in edges}
    for a in e:
        for b in e:
            if set(a)&set(b):
                continue
            v, = set(range(7))-set(a)-set(b)
            for z in permutations(b):
                if all(tuple(sorted((v,i,j))) in e for i,j in zip(a,z)):
                    return True
    return False


@cache
def face_data(edges):
    """Tight-face affine dimension: linear rank minus one (all row sums are 4)."""
    e = [set(TRIPLES[k]) for k in edges]
    tight = [s for s in combinations(range(7),4) if not any(t<=set(s) for t in e)]
    assert all(any(t<=set(s) for t in e) for s in combinations(range(7),5))
    basis = ()
    for s in tight:
        r=eliminate(tuple(int(i in s) for i in range(7)),basis)
        if any(r):
            basis=extend_basis(basis,r)
    return len(basis)-1, matching(edges)


def extensions(supports, width):
    """A new largest vertex must complete a progression in each independent four-set."""
    result=set()
    for a in supports:
        fours=[s for s in combinations(a,4) if independent(s)]
        candidates=None
        for s in fours:
            new={2*y-x for x,y in combinations(s,2) if a[-1]<2*y-x<=width}
            candidates=new if candidates is None else candidates & new
            if not candidates:
                break
        if candidates is None:
            candidates=range(a[-1]+1,width+1)
        result.update(a+(x,) for x in candidates)
    return result


def materialize(planes, rays, width):
    seven=set()
    for b in planes:
        for i in range(1,width):
            for j in range(1,width-i+1):
                g=recover(b,(i,j))
                if g is not None and sum(g)<=width:
                    seven.add(points(g))
    for g in rays:
        a=points(g)
        for d in range(1,width//a[-1]+1):
            seven.add(tuple(d*x for x in a))
    return seven


def direct(N):
    """Independent increasing-prefix enumeration, without the flat classification.
    Store ordered independent triples and quads as tuples of actual points.
    A quad without a newly completed AP would extend to a forbidden independent five.
    """
    stats=Counter()
    prefix_counts=Counter()
    catalogue=set()
    def visit(a, threes, fours):
        n=len(a)
        if n>=5:
            prefix_counts[n]+=1
            stats[n]+=N-a[-1]
        if n==7:
            catalogue.add(a)
        if fours:
            possible={2*y-x for x,y in combinations(fours[0],2) if a[-1]<2*y-x<N}
        else:
            possible=range(a[-1]+1,N)
        for z in possible:
            # b is the middle of (a,b,z) exactly if 2*b-z is an earlier selected point.
            pairs=[(2*b-z,b) for b in a if 2*b-z in a]
            if any(not any(x in s and y in s for x,y in pairs) for s in fours):
                continue
            q=fours+[s+(z,) for s in threes if not any(x in s and y in s for x,y in pairs)]
            t=threes+[(x,y,z) for x,y in combinations(a,2) if x+z!=2*y]
            visit(a+(z,),t,q)
    visit((0,),[],[])
    return prefix_counts,stats,catalogue


def cube_count(supports,N):
    prim={primitive(a) for a in supports}
    canonical={min(a,reflect(a)) for a in prim}
    return len(supports),len(prim),len(canonical),sum(N-a[-1] for a in supports)


def null_line(basis):
    """Primitive generator for the one-dimensional integer kernel."""
    j, = [i for i in range(6) if all(i!=p for p,_ in basis)]
    scale = lcm(*(r[p] for p,r in basis))
    v = [0]*6
    v[j] = scale
    for p,r in basis:
        v[p] = -r[j]*(scale//r[p])
    return normalize(tuple(v))


def generating_function(planes, isolated, small_models, N):
    """Compile the exact ordinary generating function by gap diameter.
    Intersect each plane with each of the six coordinate hyperplanes to
    find its two boundary rays. Test their saturated lattice via the 2x2
    minors; this uses no finite enumeration bound or rounding.
    """
    from fractions import Fraction
    terms = Counter()
    corrections = Counter(sum(r) for r in isolated)
    common = set()
    leading = Fraction()
    unit_minor = 0
    for b in planes:
        borders=set()
        for i in range(6):
            row=eliminate(tuple(int(j==i) for j in range(6)),b)
            if not any(row):
                continue
            v=null_line(extend_basis(b,row))
            if min(v) >= 0:
                borders.add(v)
            elif max(v) <= 0:
                borders.add(tuple(-x for x in v))
        u,v=sorted(borders)
        minors=[abs(u[i]*v[j]-u[j]*v[i]) for i,j in combinations(range(6),2)]
        assert gcd(*minors)==1
        if 1 in minors:
            unit_minor+=1
        du,dv=sorted((sum(u),sum(v)))
        terms[du+dv,du,dv]+=1
        leading+=Fraction(1,6*du*dv)
    for a,b in combinations(planes,2):
        combined=a
        for _,row in b:
            residual=eliminate(row,combined)
            if any(residual):
                combined=extend_basis(combined,residual)
        # Distinct planes intersect in dimension zero or one.
        assert len(combined) in (5,6)
        if len(combined)==5:
            v=null_line(combined)
            if min(v)>0:
                common.add(v)
            elif max(v)<0:
                common.add(tuple(-x for x in v))
    for v in common:
        multiplicity=sum(all(sum(x*y for x,y in zip(r,v))==0 for _,r in b) for b in planes)
        assert multiplicity>=2
        corrections[sum(v)]-=multiplicity-1
    groups=sorted((*p,c) for p,c in terms.items())
    rays=sorted((d,c) for d,c in corrections.items() if c)
    period=lcm(*(m for d,a,b,c in groups for m in (a,b)),*(d for d,c in rays))
    assert groups==[(6,2,4,1),(8,2,6,1),(8,4,4,3),(10,2,8,4),(10,4,6,5),(14,6,8,4)]
    assert rays==[(7,6),(8,1),(9,2),(10,-3),(11,2),(12,-2),(14,4),(16,2),(18,9),(21,4),(22,2),(23,2),(24,4),(28,2)]
    assert len(common)==4 and leading==Fraction(5,32) and period==1275120
    assert unit_minor==len(planes)
    # At a primitive hth root, regular plane terms cannot cancel poles of
    # ray terms. The listed nonzero residues force every maximal prime power
    # of the displayed period to divide the least quasiperiod.
    pole_orders=(16,9,5,7,11,23)
    pole_sums={h:sum(Fraction(c,d) for d,c in rays if d%h==0) for h in pole_orders}
    assert all(pole_sums.values()) and lcm(*pole_orders)==period
    assert all(a%h and b%h for _,a,b,_ in groups for h in pole_orders)
    A=sum(Fraction(c,a*b) for _,a,b,c in groups)
    B=(sum(Fraction(c,a*b)*(Fraction(a+b-2,2)-d) for d,a,b,c in groups)
       +sum(Fraction(c,d) for d,c in rays))
    quadratic=(A+B)/2
    assert quadratic==Fraction(-604619,637560)
    # The generic midpoint hypergraph on each plane determines a facet.
    # Every additional midpoint cuts out a primitive line, giving a finite
    # exhaustive check of the nongeneric possibilities for all interval widths.
    exceptional=set(isolated)
    for b in planes:
        generic=tuple(i for i,r in enumerate(GAP_ROWS) if not any(eliminate(r,b)))
        assert face_data(generic)[0]==6
        for other in GAP_ROWS:
            reduced=eliminate(other,b)
            if any(reduced):
                v=null_line(extend_basis(b,reduced))
                if min(v)>0:
                    exceptional.add(v)
                elif max(v)<0:
                    exceptional.add(tuple(-q for q in v))
    nonfacet_diameters=Counter()
    for g in exceptional:
        if face_data(edge_ids(points(g)))[0]<6:
            nonfacet_diameters[sum(g)]+=1
    assert nonfacet_diameters=={8:1,10:1,18:3}
    # Nonfacet seven-AP subpatterns cannot occur here (a subpattern of an
    # eight-AP has primitive diameter at most 7).
    assert all(d>7 for d in nonfacet_diameters)
    # The six internal single deletions of an eight-AP are unique; deleting
    # an endpoint gives single 7-APs with multiplicity two exactly when a
    # length-nine progression exists. Thus domination subtracts 8 P_7-P_8,
    # where P_m(N)=sum_{d>=1} max(0,N-m*d).
    facet_rays=Counter(dict(rays))
    for d,c in nonfacet_diameters.items():
        facet_rays[d]-=c
    facet_rays[7]-=8
    facet_rays[8]+=1
    assert all(facet_rays[d]==dict(rays)[d]+{7:-8,10:-1,18:-3}.get(d,0) for d,_ in rays)
    # The coefficient of z^s counts oriented supports of diameter s with
    # least vertex zero. Each translated placement contributes at N>s with
    # weight N-s, i.e. multiply this series by z/(1-z)^2.
    counts=[0]*N
    for d,a,b,multiplicity in groups:
        row=[int(i==d) for i in range(N)]
        for increment in (a,b):
            for s in range(increment,N):
                row[s]+=row[s-increment]
        for i,v in enumerate(row):
            counts[i]+=multiplicity*v
    for d,c in rays:
        for i in range(d,N,d):
            counts[i]+=c
    hist=Counter(t[-1] for t in small_models)
    assert counts==[hist[i] for i in range(N)]
    check={m:sum((m-d)*counts[d] for d in range(m)) for m in (7,8,11,16,32,33,100,N)}
    print('OGF diameter terms (d,a,b,c):',groups)
    print('OGF signed ray corrections (d,c):',rays)
    print('Four overlapping primitive gap rays:',sorted(common))
    print('All saturated indices 1; explicit determinant-one coordinate minors:',unit_minor,'/ 18')
    print('Cubic and quadratic coefficients:',leading,quadratic,'; least quasiperiod:',period)
    print('Nonzero primitive-root residues, up to common factors:',pole_sums)
    print('All-width nongeneric ray count and maximum diameter:',len(exceptional),max(map(sum,exceptional)))
    print('All-width facet OGF: subtract 8 P_7 + P_10 + 3 P_18 from the seven-support counts.')
    P=lambda m:sum(max(0,N-m*d) for d in range(1,(N-1)//m+1))
    assert check[N]-8*P(7)-P(10)-3*P(18)==1413764
    print('OGF placements (all diameter coefficients independently checked through N-1):',check)
    return counts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct',action='store_true',help='also independently enumerate all prefixes in the full interval')
    args=parser.parse_args()
    start=monotonic()
    leaves=classify()
    assert all(len(b) in (4,5) for b in leaves)
    planes=sorted(b for b in leaves if len(b)==4)
    rays={ray(b) for b in leaves if len(b)==5}
    isolated={g for g in rays if not any(all(sum(x*y for x,y in zip(r,g))==0 for _,r in b) for b in planes)}
    print('gap flats, raw rays, isolated rays, reflection classes:',
          len(planes),len(rays),len(isolated),len({min(g,g[::-1]) for g in isolated}),flush=True)
    for b in planes:
        es=tuple(i for i,r in enumerate(GAP_ROWS) if not any(eliminate(r,b)))
        assert len(es)==5 and matching(es)
    assert (len(planes),len(rays),len(isolated))==(18,77,41)
    N=212
    seven=materialize(planes,isolated,N-1)
    generating_function(planes,isolated,seven,N)
    eight=extensions(seven,N-1)
    nine=extensions(eight,N-1)
    assert not nine and {primitive(a) for a in eight}=={tuple(range(8))}
    seven_stats=cube_count(seven,N)
    eight_stats=cube_count(eight,N)
    print('Size 7: translated-to-zero, primitive, reflected primitive, actual placements:',seven_stats)
    print('Size 8: translated-to-zero, primitive, reflected primitive, actual placements:',eight_stats)
    assert seven_stats==(20423,12629,8000,1444178) and eight_stats==(30,1,1,3105)
    octad_basis=()
    for u in combinations(range(8),4):
        if independent(u):
            row=eliminate(tuple(int(i in u) for i in range(8)),octad_basis)
            if any(row):
                octad_basis=extend_basis(octad_basis,row)
    assert len(octad_basis)==8
    print('Projected and global eight-point facets:',eight_stats[-1])
    shapes={min(primitive(s),reflect(primitive(s))) for s in seven}
    classes=Counter()
    bad=[]
    for p in sorted(shapes):
        dim,matched=face_data(edge_ids(p))
        count=(1 if p==reflect(p) else 2)*sum(N-d*p[-1] for d in range(1,(N-1)//p[-1]+1))
        classes[dim,matched,False]+=1
        classes[dim,matched,True]+=count
        if dim<6:
            bad.append((p,dim))
    matched=sum(t for (dim,f,actual),t in classes.items() if f and not actual)
    local=sum(t for (dim,_,actual),t in classes.items() if dim==6 and actual)
    local_classes=sum(t for (dim,_,actual),t in classes.items() if dim==6 and not actual)
    print('Matched seven-classes, local facet classes, local facet placements:',matched,local_classes,local)
    print('Nonfacet classes and tight-face dimensions:',bad)
    assert (matched,local_classes,local)==(7979,7996,1435900)
    dominated=set()
    for s in eight:
        for a in range(N-s[-1]):
            dominated.update(combinations(tuple(a+u for u in s),7))
    assert all(face_data(edge_ids(s))[0]==6 for s in dominated)
    print('Dominated by an 8-AP, individually separated rank cuts, global facets:',
          len(dominated),seven_stats[-1]-len(dominated),local-len(dominated))
    assert len(dominated)==22136
    # Entirely independent enumeration with no midpoint-system or template library.
    for M in (11,16):
        _,small,native=direct(M)
        assert native=={s for s in seven if s[-1]<M}
        exhaustive=Counter()
        for k in range(5,M+1):
            for s in combinations(range(M),k):
                if all(not independent(u) for u in combinations(s,5)):
                    exhaustive[k]+=1
        assert exhaustive==small
        print(f'Independent prefix and raw subset checks at width {M}:',dict(sorted(small.items())))
    if args.direct:
        print('Running independent full prefix enumeration ...',flush=True)
        p,c,native=direct(N)
        assert native==seven
        assert c=={5:235490644,6:69715095,7:1444178,8:3105}
        print('Full direct counts, translated and actual:',sorted(p.items()),sorted(c.items()))
    print(f'Verified in {monotonic()-start:.2f} seconds.')


if __name__=='__main__':
    main()
