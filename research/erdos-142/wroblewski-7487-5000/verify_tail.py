"""Check a uniform progression-free interval exponent using exact integers."""
from bisect import bisect_right
from functools import cache
from itertools import combinations
from pathlib import Path
import json
import math
import sys


def verify(data):
    numerator, denominator = data['power']
    assert numerator > denominator > 0

    @cache
    def ordinary(label):
        points = data['integer'][str(label)]['points']
        assert points and points == sorted(set(points)) and points[0] >= 0
        w=points[-1]
        direct=bytearray((2*w+8)//8)
        reflected=bytearray(len(direct))
        for x in points:
            direct[x//8] |= 1 << (x%8)
            t=2*w-x
            reflected[t//8] |= 1 << (t%8)
        direct=int.from_bytes(direct,'little')
        reflected=int.from_bytes(reflected,'little')
        assert all(direct & (reflected >> (2*w-2*b)) == 1 << b for b in points)
        return len(points), points[-1]

    @cache
    def alphabet(label, a, b):
        row = data['modular'][label]
        m = row['m']
        points = {(a*x+b) % m for x in row['points']}
        assert m > 0 and len(points) == len(row['points']) and points
        assert all((2*v-u) % m not in points for u in points for v in points if u != v)
        return m, sorted(points)

    @cache
    def prefix(qs, target, limit):
        """Count one centered-sphere layer with encoded value strictly below limit."""
        if target < 0 or limit <= 0:
            return 0
        if not qs:
            return int(target == 0)
        q = qs[-1]
        assert type(q) is int and q >= 2 and q%2 == 0
        weight = math.prod(2*x-1 for x in qs[:-1])
        total = 0
        for x in range(q):
            e, remainder = divmod((2*x-q+1)**2 - 1, 8)
            assert remainder == 0
            total += prefix(qs[:-1], target-e, min(limit-x*weight, (weight+1)//2))
        return total

    widths = set()

    def witness(row):
        count, span = construct(row)
        widths.add((count, span + 1))
        return count, span

    def construct(row):
        kind = row[0]
        if kind == 'shrink':
            _,source,k=row
            count,span=witness(source)
            assert 0<k<=count
            return k,span
        if kind == 'integer':
            return ordinary(row[1])
        if kind == 'split':
            u,v=witness(row[1]);s,t=witness(row[2])
            return u+s,2*max(v,t)+min(v,t)+1
        if kind == 'weakcrop':
            _, qs, q, e, claimed, lo, hi = row
            assert q>0 and 0<=lo<hi
            f=lambda i:abs(2*i-(q-1))//2
            for a,b in combinations(range(q),2):
                c=2*b-a
                if c<q:
                    assert 2*f(b)<=f(a)+f(c) and not f(a)==f(b)==f(c)
            m=math.prod(2*x-1 for x in qs)
            count=sum(prefix(tuple(qs),e-f(x),hi-x*m)-prefix(tuple(qs),e-f(x),lo-x*m) for x in range(q))
            assert count==claimed
            return count,hi-lo-1
        if kind == 'sparse':
            _, qs, weights, expected, width = row
            assert weights and all(type(g) is int and g >= -1 for g in weights)
            for a,b in combinations(range(len(weights)),2):
                c = 2*b-a
                if c < len(weights) and min(weights[a],weights[b],weights[c]) >= 0:
                    assert 2*weights[b] >= weights[a]+weights[c]
                    assert not weights[a] == weights[b] == weights[c]
            modulus = math.prod(2*s-1 for s in qs)
            lower_length = (modulus+1)//2
            assert width == (len(weights)-1)*modulus+lower_length
            count = sum(prefix(tuple(qs),g,lower_length) for g in weights if g>=0)
            assert count == expected
            return count,width-1
        if kind == 'weak':
            _, qs, q, kind, e, expected, width = row
            assert q > 0 and kind in (0,1)
            if q%2 == 0:
                charges = [abs(2*x-(q-1))//2 for x in range(q)]
            elif kind == 0:
                charges = [abs(2*x-(q-2))//2 for x in range(q)]
            else:
                charges = [abs(x-q//2) for x in range(q)]
            # Weak midpoint convexity and no nonconstant monochromatic AP.
            for a,b in combinations(range(q),2):
                c=2*b-a
                if c < q:
                    assert charges[a]+charges[c] >= 2*charges[b]
                    assert not (charges[a] == charges[b] == charges[c])
            modulus = math.prod(2*s-1 for s in qs)
            lower_length = (modulus+1)//2
            assert width == (q-1)*modulus+lower_length
            count = sum(prefix(tuple(qs),e-h,lower_length) for h in charges)
            assert count == expected
            return count,width-1
        if kind in ('sphere', 'crop'):
            qs, e, claimed = row[1:4]
            low, stop = (0, row[4]) if kind == 'sphere' else (row[4], row[5]+1)
            assert 0 <= low < stop and e >= 0
            count = prefix(tuple(qs), e, stop) - prefix(tuple(qs), e, low)
            assert count == claimed
            return count, stop-low-1
        assert kind == 'digit'
        _, high, label, a, b, cutoff = row
        count, upper = witness(high)
        m, digit = alphabet(label, a, b)
        assert count > 0 and cutoff >= 0
        return (count-1)*len(digit) + bisect_right(digit,cutoff), m*upper + cutoff

    # The input row order is a proposed contiguous cover, independently tested.
    through=0
    for row in data['small_rows']:
        k,w=witness(row)
        assert k>through and (w+1)**denominator <= (through+1)**numerator
        through=k
    assert through>=data['small_through']
    print(f"Small cardinalities checked through {through:,}.")
    through=data['induction']['start']-1
    for row in data['rows']:
        count, upper = witness(row)
        assert count > through
        assert (upper+1)**denominator <= (through+1)**numerator
        through = count
    step = data['induction']
    d, m, b = step['count'], step['modulus'], step['factor']
    qs = tuple(step['digits'])
    assert m == math.prod(2*q-1 for q in qs)
    assert prefix(qs, step['energy'], (m+1)//2) == d
    start = step['start']
    assert 2 <= start and step['seed_end'] == d*start <= through
    assert 1 < b < d and start*(d-b) >= d-1
    assert m**denominator <= b**numerator
    print(f'{len(data["rows"])} certified rows cover each n from {start:,} through {through:,}.')
    print(f'Digit count {d:,}, modulus {m:,}, and induction factor {b:,} verified.')
    print(f'Uniform exponent {numerator}/{denominator} certified for positive n up through {data["small_through"]:,} and all n ≥ {start:,}.')


    return widths


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('replay149.json')
    verify(json.loads(path.read_text()))
