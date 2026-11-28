"""Check a uniform progression-free interval exponent using exact integers."""
from bisect import bisect_left, bisect_right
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
        support = set(points)
        assert all(2*b-a not in support for a,b in combinations(points, 2))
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

    def witness(row):
        kind = row[0]
        if kind == 'integer':
            return ordinary(row[1])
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
    through = 0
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
    print(f'{len(data["rows"])} certified rows cover every n from 1 through {through:,}.')
    print(f'Digit count {d:,}, modulus {m:,}, and induction factor {b:,} verified.')
    print(f'Uniform exponent {numerator}/{denominator} certified for every positive integer.')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('certificate.json')
    verify(json.loads(path.read_text()))
