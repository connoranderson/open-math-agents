"""Verify the largest-radius charge and its two-layer consequences."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil, comb
from pathlib import Path

import radius_tail_verify
import verify_hull
import verify_layers

HERE = Path(__file__).resolve().parent
P = 41278

def main():
    for line in (HERE / 'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ')
        assert sha256((HERE / name).read_bytes()).hexdigest() == digest
    radius_tail_verify.main()
    assert all(verify_hull.penalty(d)==radius_tail_verify.penalty(d) for d in range(55))
    one_layer = [ceil(verify_hull.lower_bound(h)+(57-h)*Fraction(P,870)) for h in range(15,58)]
    assert min(one_layer)==3790
    print('At least 15 outer vertices:',min(one_layer))
    weights = json.loads((HERE / 'layers_dual.json').read_text())
    # Cache the exact results of the original certificates for repeated inputs.
    verify_layers.class_cost = lru_cache(None)(verify_layers.class_cost)
    @lru_cache(None)
    def shell(h,q):
        return verify_layers.shell(h,q,weights)
    for h in range(3,15):
        outer_loss,outer_cost = shell(h,0)
        data = []
        for j in range(3,58-h):
            inner_loss,inner_cost = shell(j,h)
            cost = Fraction(max(outer_cost,h*P)+max(inner_cost,j*P)+(57-h-j)*P)
            Dmax = 43092-outer_loss-inner_loss
            R = Fraction(870*comb(57,5)-3*(11094*Dmax+25500*comb(57,3)),870)+cost/870
            data.append((j,ceil(R)))
        j0 = next(j for j,val in data if val>0)
        guarantee = min(val for j,val in data if j>=j0)
        assert guarantee>0
        print(h,j0,guarantee)

if __name__=='__main__':
    main()
