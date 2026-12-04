"""Certify a modular product with extra points using high-coordinate sums and differences."""
import json
from pathlib import Path
import sys

def bits(xs):
    b=bytearray(max(xs)//8+1)
    for x in xs:b[x//8]|=1<<(x%8)
    return int.from_bytes(b,"little")

def verify(row):
    a,d,m,off,z=(row[k] for k in ("high","digits","modulus","offset","extras"))
    assert a==sorted(set(a)) and d==sorted(set(d)) and z==sorted(set(z))
    assert a[0]==0 and 0<=d[0]<=d[-1]<m and off>=0 and z[0]>=0
    H,D,Z=set(a),set(d),set(z)
    W=a[-1]
    one=bits(a);mir=bits([2*W-x for x in a])
    assert all(one & (mir>>(2*W-2*b))==1<<b for b in a)
    assert all((2*j-i)%m not in D for i in d for j in d if i!=j)
    rev=bits([W-x for x in a]); plus=0;diff=0
    for x in a:
        plus |= one<<x
        diff |= rev<<(2*x)
    plus=plus.to_bytes((plus.bit_length()+7)//8,"little")
    diff=diff.to_bytes((diff.bit_length()+7)//8,"little")
    def occupied(v,idx):return 0<=idx<8*len(v) and v[idx//8]&(1<<(idx%8))
    def base(x):
        h,q=divmod(x,m)
        return q in D and h-off in H
    for x in z:
        assert not base(x)
        h,q=divmod(x,m);h-=off
        for j in d:
            # The new point is an endpoint: x=2*(m*u+j)-(m*v+i).
            i=(2*j-q)%m
            if i in D:
                assert not occupied(diff,h+W-(2*j-i-q)//m)
            # The new point is the midpoint: 2*x=(m*u+j)+(m*v+i).
            i=(2*q-j)%m
            if i in D:
                assert not occupied(plus,2*h+(2*q-j-i)//m)
    together=Z | {m*(u+off)+j for u in H for j in D}
    assert len(together)==len(H)*len(D)+len(Z)
    for idx,x in enumerate(z):
        for y in z[:idx]:
            assert 2*y-x not in together and 2*x-y not in together
            assert (x+y)%2!=0 or (x+y)//2 not in together
    lo=min(a[0]*m+off*m+d[0],z[0])
    hi=max((a[-1]+off)*m+d[-1],z[-1])
    return len(a)*len(d)+len(z),hi-lo+1

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    for path in sys.argv[1:]:
        row=json.loads(Path(path).read_text()); print(path,verify(row))
