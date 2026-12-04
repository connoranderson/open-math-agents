"""Exact cyclic interval enumeration for the proposed global-extrema move."""
from collections import Counter
from itertools import accumulate

def interval_volume(bits, radius):
    length = len(bits)
    weight = sum(bits)
    prefix = list(accumulate((1-2*b for b in bits), initial=0))
    count = int(weight <= radius) + int(length-weight <= radius)
    for i in range(length):
        for j in range(i+1, length):
            distance = weight + prefix[j] - prefix[i]
            count += (distance <= radius) + (length-distance <= radius)
    return count

def direct_volume(bits, radius):
    length = len(bits)
    full = (1 << length)-1
    center = sum(b << i for i,b in enumerate(bits))
    count = int(center.bit_count() <= radius) + int((full ^ center).bit_count() <= radius)
    for a in range(length):
        for b in range(a+1, length):
            interval = (1 << b)-(1 << a)
            count += ((center ^ interval).bit_count() <= radius)
            count += ((full ^ center ^ interval).bit_count() <= radius)
    return count

def excursions(sign, steps):
    return [sign, -sign]*steps

up = []
for u in range(14):
    if u==3:
        up.extend(excursions(1,32))
    up.append(1)
down = []
for u in range(14,0,-1):
    if u in (13,9):
        down.extend(excursions(-1,16))
    down.append(-1)
original = [int(s<0) for s in up+down]
folded = [int(s<0) for s in up] + [int(s>0) for s in down]
assert len(original)==156 and sum(original)==78
heights = Counter(accumulate((1-2*b for b in original),initial=0))
assert min(heights)==0 and max(heights)==14 and heights[0]==2 and heights[14]==1
for bits, expected in [(original,7037),(folded,7001)]:
    assert interval_volume(bits,74)==expected==direct_volume(bits,74)
print("Verified n=156, k=2, d=74: 7037 before folding and 7001 afterward.")
