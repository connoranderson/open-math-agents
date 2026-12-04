"""Independent finite checks in homogeneous barycentric coordinates for the square."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod


class Group:
    def __init__(self, moduli):
        self.moduli = moduli
        self.points = list(product(*(range(n) for n in moduli)))
        index = {p: i for i, p in enumerate(self.points)}
        self.k = len(self.points)
        self.add = [[index[tuple((a+b) % n for a, b, n in zip(x, y, moduli))]
                     for y in self.points] for x in self.points]
        self.neg = [index[tuple(-a % n for a, n in zip(x, moduli))] for x in self.points]
        self.twotorsion = sum(self.add[x][x]==0 for x in range(self.k))

    def scale(self, n, x):
        out = 0
        for _ in range(n):
            out = self.add[out][x]
        return out

    def total(self, xs):
        out = 0
        for x in xs:
            out = self.add[out][x]
        return out

    def generates(self, xs):
        subgroup = {0}
        for x in xs:
            step = {self.scale(n,x) for n in range(self.k)}
            subgroup = {self.add[y][z] for y in subgroup for z in step}
            if len(subgroup)==self.k:
                return True
        return len(subgroup)==self.k

    def automorphisms(self):
        result=[]
        for images in product(range(self.k),repeat=len(self.moduli)):
            if any(self.scale(n,a) for n,a in zip(self.moduli,images)):
                continue
            action=tuple(self.total(self.scale(n,x) for n,x in zip(v,images)) for v in self.points)
            if len(set(action))==self.k:
                result.append(action)
        return result


# The fourth vertex has basis coordinates (-1,1,1) in the first three vertices.
# D4 consists of the vertex permutations preserving opposite pairs.
corners=((1,0,0),(0,1,0),(0,0,1),(-1,1,1))
symmetries=[p for p in permutations(range(4)) if {p[0],p[3]} in ({0,3},{1,2})]
assert len(symmetries)==8


def square_actions(g, core):
    for p in symmetries:
        rows=zip(*(corners[j] for j in p[:3]))
        yield tuple(g.total(x if a==1 else g.neg[x] for a,x in zip(row,core) if a)
                    for row in rows)


def square_average(g):
    classes={min(square_actions(g,c)) for c in product(range(g.k),repeat=3)}
    by_total=Counter(g.total(c) for c in classes)
    for t in range(g.k):
        fixed=sum(g.add[a][a]==t for a in range(g.k))
        reflection_orbits=(g.k+fixed)//2
        assert by_total[t]==reflection_orbits*(reflection_orbits+1)//2
    assert 8*len(classes)==g.k*(g.k*g.k+4*g.k+2+g.twotorsion)
    return Fraction(len(classes),g.k)


def direct_extensions(g,m):
    # Orbit representatives under square symmetries, apex permutations and group automorphisms.
    # Generation selects injections of the dual quotient into the homogeneous rational torus.
    aut=g.automorphisms()
    minima={c:min(square_actions(g,c)) for c in product(range(g.k),repeat=3)}
    classes=set()
    for apex in combinations_with_replacement(range(g.k),m):
        total=g.neg[g.total(apex)]
        for x,y in product(range(g.k),repeat=2):
            z=g.add[total][g.neg[g.add[x][y]]]
            c=(x,y,z)
            if not g.generates(c+apex):
                continue
            key=min((minima[tuple(a[h] for h in c)],tuple(sorted(a[h] for h in apex))) for a in aut)
            classes.add(key)
    return len(classes)


def reflection_extensions(g,m):
    # A different coordinate chart uses (t,u,v) and unordered reflection classes.
    aut=g.automorphisms()
    fixed_sum=0
    for apex in combinations_with_replacement(range(g.k),m):
        t=g.neg[g.total(apex)]
        inv=lambda x:g.add[t][g.neg[x]]
        rep=lambda x:min(x,inv(x))
        representatives=sorted({rep(x) for x in range(g.k)})
        apfix=[a for a in aut if tuple(sorted(a[h] for h in apex))==apex]
        for x,y in combinations_with_replacement(representatives,2):
            if g.generates(apex+(x,y)):
                fixed_sum+=sum(tuple(sorted((rep(a[x]),rep(a[y]))))==(x,y) for a in apfix)
    quotient,remainder=divmod(fixed_sum,len(aut))
    assert remainder==0
    return quotient


def closed_coefficient(k):
    remaining=k
    two_adic_order=0
    mass=Fraction(1)
    for p in range(2,k+1):
        exponent=0
        while remaining%p==0:
            remaining//=p
            exponent+=1
        if p==2:
            two_adic_order=exponent
        mass*=prod(Fraction(1,p)/(1-Fraction(1,p**i)) for i in range(1,exponent+1))
    correction=2*(1-Fraction(1,2**two_adic_order))
    return mass*((k+1)*(k+3)+correction)/(8*factorial(k-1))


def odd_prime_extensions(p,m):
    h=(p-1)//2
    total=0
    for a in range(1,p):
        if (p-1)%a:
            continue
        phi=sum(gcd(i,a)==1 for i in range(1,a+1))
        s=a//gcd(a,2)
        b=comb(h+2,2) if s==1 else (1+h//2 if s==2 else 1)
        total+=phi*b*comb(m//a+(p-1)//a,(p-1)//a)
    n,r=divmod(total,p-1)
    assert r==0
    return n-1


def main():
    groups=[(2,),(3,),(4,),(2,2),(5,),(6,),(7,),(8,),(4,2),(2,2,2),(9,),(3,3),(10,),(12,),(6,2)]
    coeff=Counter()
    for moduli in groups:
        g=Group(moduli)
        avg=square_average(g)
        coeff[g.k]+=avg/(factorial(g.k-1)*len(g.automorphisms()))
    assert [coeff[k] for k in range(2,7)]==[2,Fraction(3,4),Fraction(73,144),Fraction(1,16),Fraction(1,30)]
    assert all(coeff[k]==closed_coefficient(k) for k in coeff)
    print("Barycentric D4 orbit averages verified on",len(groups),"finite groups.")
    print("Leading coefficients for k=2..6:",", ".join(str(coeff[k]) for k in range(2,7)))
    for moduli in [(2,),(3,),(4,),(2,2),(5,),(6,)]:
        g=Group(moduli)
        results=[]
        for m in range(5):
            n=direct_extensions(g,m)
            assert n==reflection_extensions(g,m)
            if g.k==2:
                assert n==2*m+2-m%2
            if g.k in (3,5):
                assert n==odd_prime_extensions(g.k,m)
            results.append(n)
        print("Type",moduli,"exact classes at apex counts 0..4:",results)


if __name__=="__main__":
    main()
