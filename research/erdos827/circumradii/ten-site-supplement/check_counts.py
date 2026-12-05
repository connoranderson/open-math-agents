"""Verify the two 10-site endpoints and their numerical scope at 57 sites."""
from math import comb

def required_rainbows(n,d):
    numerator=290*comb(n,5)-(290*(n-18)-216)*d-(435*(n-3)+2010)*comb(n,3)
    return -((-numerator)//290)

assert 180-9==171 and 45*4==180 and comb(10,4)==210
assert [comb(10,4)-k for k in (172,170)]==[38,40]
assert 673+63361+675==64709
assert 1+264+158+180+7650==8253
assert [d*comb(57,4)//comb(10,4) for d in (172,170)]==[323532,319770]
assert (57*56//2)*27==43092 and 43092-42196==896
assert required_rainbows(57,42196)==29 and required_rainbows(57,42197)==-9
for d,global_cap,lower in [(172,41939,9861),(170,41451,28529)]:
    assert d*comb(57,3)//comb(10,3)==global_cap
    assert required_rainbows(57,global_cap)==lower
print("Verified the local counts, the 57-site averaging calculation, and the conditional charge thresholds.")
