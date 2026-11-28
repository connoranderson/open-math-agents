"""Compare the coloring search with enumeration of every symmetric subset."""
from pathlib import Path
import subprocess
import sys

binary = Path(sys.argv[1]).resolve()
checks = 0
for n in range(1, 34):
    pairs = [(1 << i) | (1 << (n-1-i)) for i in range(n//2)]
    if n % 2:
        pairs.append(1 << (n//2))
    masks = [0]
    for pair in pairs:
        masks.extend([mask | pair for mask in masks])
    def progression_free(mask):
        for step in range(1, (n-1)//3+1):
            adjacent = mask & (mask >> step)
            if adjacent & (adjacent >> (2*step)):
                return False
        return True
    attainable = {x.bit_count() for x in masks if progression_free(x)}
    for size in range(1, n+1):
        result = subprocess.check_output([binary,str(n),str(size)], text=True).split()
        assert result[0] in ('SAT','UNSAT')
        assert (result[0] == 'SAT') == (size in attainable), (n,size,result)
        if result[0] == 'SAT':
            points = set(map(int,result[1:]))
            assert len(points) == size and all(1 <= x <= n for x in points)
            assert points == {n+1-x for x in points}
            assert progression_free(sum(1 << (x-1) for x in points))
        checks += 1
print(f'{checks} cardinality decisions agree with exhaustive subset enumeration on lengths 1..33')
