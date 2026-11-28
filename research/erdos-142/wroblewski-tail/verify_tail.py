"""Replay Wróblewski tail certificates using Python 3 integer arithmetic."""
from functools import cache
import json
from pathlib import Path

def charge(q, x):
    square = (2*x - q + 1)**2
    assert square % 8 == 1
    return (square - 1)//8

def prefix(digits, energy, limit):
    """Number of tuples of the indicated energy encoding at most limit."""
    strides = [1]
    for q in digits:
        assert isinstance(q, int) and q >= 2 and q % 2 == 0
        strides.append(strides[-1] * (2*q - 1))

    @cache
    def count(i, e, ceiling):
        if e < 0 or ceiling < 0:
            return 0
        if i == 0:
            return int(e == 0)
        q, stride = digits[i-1], strides[i-1]
        # All lower legal digits together encode at most (stride-1)/2.
        lower_max = (stride-1)//2
        return sum(count(i-1, e-charge(q, x), min(lower_max, ceiling-x*stride))
                   for x in range(min(q-1, ceiling//stride)+1))
    return count(len(digits), energy, limit)

def verify(data):
    intervals = []
    for row in data['spheres']:
        low, high = row['low'], row['high']
        assert 0 <= low <= high
        digits, energy = row['digits'], row['energy']
        cardinal = prefix(digits, energy, high) - prefix(digits, energy, low-1)
        assert cardinal == row['count'], (row, cardinal)
        intervals.append((row['first'], cardinal, high-low+1))
    through = data['start']-1
    for first, cardinal, width in sorted(intervals):
        assert width**2 <= first**3 and first <= cardinal
        assert first <= through+1, (through, first)
        through = max(through, cardinal)
    assert through >= data['seed_end']
    step = data['induction']
    m, d, b = step['modulus'], step['count'], step['factor']
    computed = 1
    for q in step['digits']:
        computed *= 2*q-1
    assert m == computed and prefix(step['digits'], step['energy'], (m-1)//2) == d
    assert m*m <= b**3 and 0 < b < d
    start, end = data['start'], data['seed_end']
    assert start >= 2 and end == start*d and (d-b)*start >= d-1 and d >= 2
    # n>end and q=ceil(n/d) imply q>start and n >= d*q-(d-1) >= b*q.
    print(f"{len(intervals)} sphere rows verified.")
    print(f"Unbroken seed coverage: [{start:,}, {through:,}]. Required through {end:,}.")
    print(f"Induction: {d:,} digits modulo {m:,}, factor {b:,}.")

if __name__ == '__main__':
    verify(json.loads(Path(__file__).with_name('tail-certificate.json').read_text()))
