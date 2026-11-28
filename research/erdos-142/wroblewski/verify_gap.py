"""Independent, exact replay of every mathematical construction in a certificate."""
from pathlib import Path
from functools import cache
from itertools import combinations
import json,math,sys
p=Path(__file__).resolve().parent
cert=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else p/'gap-certificate.json').read_text())
start,end=cert.get('range',[1408001,7000000])
@cache
def integer(label):
    a=cert['integer'][str(label)]['points']
    assert a==sorted(set(a)) and len(a)>0 and min(a)>=0
    s=set(a)
    assert all(2*y-x not in s for x,y in combinations(a,2))
    return len(a),max(a)
@cache
def digit(label,u,v):
    row=cert['modular'][label];m=row['m'];a=row['points']
    assert m>0 and len(set(a))==len(a) and a and math.gcd(m,u)==1
    s={(u*x+v)%m for x in a}
    assert all((2*b-c)%m not in s for b in s for c in s if b!=c)
    return m,sorted(s)
def layer(qs,E,L):
    assert all(q>0 and q%2==0 for q in qs)
    @cache
    def rec(k,e,limit):
        if e<0 or limit<=0:return 0
        if k==0:return int(e==0)
        q=qs[k-1];P=math.prod(2*t-1 for t in qs[:k-1])
        # All lower digits are at most halfway through their joint radix.
        full=(P+1)//2
        total=0
        for x in range(q):
            # Express the energy directly as a rational multiple of squared distance.
            t=(2*x-q+1)**2;assert t%8==1
            total+=rec(k-1,e-(t-1)//8,min(full,limit-P*x))
        return total
    return rec(len(qs),E,L)
def witness(r):
    if r[0]=='integer':return integer(r[1])
    if r[0]=='sphere':
        _,qs,e,expected,L=r
        computed=layer(qs,e,L)
        assert computed==expected,(r,computed)
        return computed,L-1
    assert r[0]=='digit'
    _,top,lab,a,b,w=r
    t,v=witness(top)
    m,s=digit(lab,a,b)
    tail=[x for x in s if x<=w]
    assert 0<=w and tail
    # For each of the t-1 high points below the maximum take all residues.
    # At the maximum take the displayed clipped residue set.
    return (t-1)*len(s)+len(tail),m*v+w
def lo_for(L):
    lo=0;hi=1
    while hi**3<L**2:hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3>=L**2:hi=mid
        else:lo=mid
    return hi
ranges=[]
for r in cert['rows']:
    k,d=witness(r);L=d+1;lo=lo_for(L)
    assert (lo-1)**3<L**2<=lo**3
    ranges.append((lo,k,L))
last=start-1
for lo,k,L in sorted(ranges):
    if lo>last+1:break
    last=max(last,k)
assert last>=end,(start,end,last)
print(f'All {len(ranges)} construction recipes validated; integer interval [{start}, {end}] covered.')
for lo,k,L in sorted(ranges):print(lo,k,L)
