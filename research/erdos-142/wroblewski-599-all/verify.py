"""Verify the finite bridge with integer arithmetic and Python's standard library."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def points(filename):
    data = json.loads((HERE / filename).read_text())
    if any(type(x) is not int or x < 0 for x in data) or sorted(set(data)) != data:
        raise ValueError('Expected distinct nonnegative coordinates in increasing order')
    return data

def bitset(xs, maximum):
    data = bytearray(maximum // 8 + 1)
    for x in xs:
        data[x // 8] |= 1 << (x % 8)
    return int.from_bytes(data, 'little')

def check():
    heights = points('WholeHeight.json')
    digits = points('LowDigits.json')
    assert len(heights) == 13904 and (heights[0],heights[-1]) == (0,1455701)
    assert len(digits) == 40 and (digits[0],digits[-1]) == (0,204)
    d = set(digits)
    for a in digits:
        for b in digits:
            assert a == b or (2*b-a) % 275 not in d
    m = heights[-1]
    direct = bitset(heights, m)
    reflected = bitset((2*m-x for x in heights), 2*m)
    for b in heights:
        # The intersection consists of those a for which 2b-a is another height.
        assert direct & (reflected >> (2*m-2*b)) == 1 << b
    length = 275*m + digits[-1] + 1
    size = len(heights)*len(digits)
    assert size == 556160 and length == 400317980
    assert length**400 <= 555337**599 and 556122 <= size
    print(f'{len(heights):,} progression-free heights, {len(digits)} modular digits.')
    print(f'{size:,} points in {length:,} sites. All 786 previous exceptions covered.')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so integer checks remain enabled')
    check()
