"""Find the limiting exponent of the fixed-width rows and fixed induction in the archive."""
from bisect import bisect_right
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import sys

def sizes(row, data):
    kind = row[0]
    if kind == 'integer':
        points = data['integer'][str(row[1])]['points']
        return len(points), points[-1]+1
    if kind == 'split':
        a, x = sizes(row[1],data)
        b, y = sizes(row[2],data)
        return a+b, 2*max(x,y)+min(x,y)-1
    if kind == 'digit':
        _, high, name, a, b, cutoff = row
        k, length = sizes(high,data)
        digit = data['modular'][name]
        m = digit['m']
        points = sorted((a*x+b)%m for x in digit['points'])
        return (k-1)*len(points)+bisect_right(points,cutoff), m*(length-1)+cutoff+1
    if kind == 'crop':
        return row[3], row[5]-row[4]+1
    if kind in ('sphere','sparse','weak'):
        return row[-2], row[-1]
    raise ValueError(kind)

@lru_cache(None)
def small_log(q):
    z = (q-1)/(q+1)
    s = Fraction(0)
    power = z
    for i in range(32):
        s += 2*power/(2*i+1)
        power *= z*z
    return s, s + 2*power/(65*(1-z*z))

@lru_cache(None)
def log_bounds(n):
    k = n.bit_length()-1
    a,b = small_log(Fraction(n,2**k))
    c,d = small_log(Fraction(2))
    return a+k*c, b+k*d

def ratio(length,n):
    a,b = log_bounds(length)
    c,d = log_bounds(n)
    return a/d,b/c

def dec(x):
    return Decimal(x.numerator)/Decimal(x.denominator)

def analyze(path):
    raw=path.read_bytes()
    if sha256(raw).hexdigest()!='6fcc3d60ea6a9a2581fc3fced8b49f69eb665faa28d061af0247aee5605031bb':
        raise ValueError('Expected the signed 599/400 certificate.json from 5650e70')
    data=json.loads(raw)
    rows=[(*sizes(row,data),str(i)) for i,row in enumerate(data['rows'])]
    rows.append((556160,400317980,'bridge'))
    widths={}
    for k,length,i in rows:
        if k not in widths or length<widths[k][0]:
            widths[k]=(length,i)
    frontier=[]
    best=None
    for k,(length,i) in sorted(widths.items(),reverse=True):
        if best is None or length<best:
            frontier.append((k,length,i))
            best=length
    frontier.reverse()
    result=[]
    last=0
    for k,length,i in frontier:
        start=last+1
        if start>1:
            result.append((*ratio(length,start),start,k,length,i))
        last=k
    step=data['induction']
    assert last>=step['seed_end']
    result.append((*ratio(step['modulus'],step['factor']),0,0,step['modulus'],'induction'))
    result.sort(reverse=True)
    for a,b in zip(result[:6],result[1:7]):
        assert b[1]<a[0]
    low,high,start,k,length,i=result[0]
    assert Fraction('1.49749999816327315349')<low<=high<Fraction('1.49749999816327315351')
    getcontext().prec=25
    print('Limiting exponent for the 263 fixed rows and fixed recurrence')
    print(f'  log({length}) / log({start}), between 1.49749999816327315349 and 1.49749999816327315351.')
    for lo,hi,n,k,length,i in result[:6]:
        print(f'  n = {n:,}; capacity {k:,}; length {length:,}; row {i}; ratio {dec(lo):.18f}.')
    print('The ordered ratios have disjoint rational enclosures.')

if __name__=='__main__':
    analyze(Path(sys.argv[1]))
