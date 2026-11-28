"""Measure all extensions of a 66-point reflection core inside any diameter-116 interval."""
import collections,itertools,sys
from pathlib import Path
n=int(sys.argv[1])
masks=list(map(int,Path(sys.argv[2]).read_text().split()))
assert len(masks)==len(set(masks))
hist=collections.Counter()
total=collections.Counter()
def free(mask):
    return all(not(mask & (mask>>d) & (mask>>(2*d)) & (mask>>(3*d)) & (mask>>(4*d))) for d in range(1,30))
for mask in masks:
    assert mask.bit_count()==33 and mask.bit_length()<=n//2
    points={x for x in range(1,n+1) if min(x,n+1-x)<=n//2 and mask>>(min(x,n+1-x)-1)&1}
    lo,hi=min(points),max(points)
    origin=hi-116
    bits=sum(1<<(x-origin) for x in points)
    assert len(points)==66 and free(bits)
    choices=[x for x in range(origin,lo+117) if x not in points and free(bits|(1<<(x-origin)))]
    counts=[1]
    for t in range(1,len(choices)+1):
        c=0
        for combo in itertools.combinations(choices,t):
            if max(hi,combo[-1])-min(lo,combo[0])<=116 and free(bits|sum(1<<(x-origin) for x in combo)):c+=1
        counts.append(c)
    mx=max(i for i,v in enumerate(counts) if v)
    hist[(len(choices),66+mx)]+=1
    for i,c in enumerate(counts):total[66+i]+=c
print('hist',sorted(hist.items()),'extensions',sorted(total.items()))
