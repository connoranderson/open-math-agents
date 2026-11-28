"""Check the two extremal cores and emit the CNF excluding them.

Run orbits.py 5 117 68 300 in the working directory first. The resulting
blocked CNF is unsatisfiable exactly when these exhaust the symmetric cores.
"""
from pathlib import Path
import os

base = Path(os.environ.get("OUTPUT_DIR", "."))
half_masks = [8495092805656311, 8495092000349943]
n = 117
source = base / "orbit-5-117-68.cnf"
header, clauses = source.read_text().split("\n", 1)
_, _, variables, count = header.split()
target = base / "enum-5-117-68.cnf"
progressions = [set(range(a, a + 5*d, d)) for d in range(1, 30)
                for a in range(1, 118 - 4*d)]
with target.open("w") as stream:
    print("p cnf", variables, int(count) + len(half_masks), file=stream)
    stream.write(clauses)
    for mask in half_masks:
        left = [i for i in range(1, 59) if mask >> (i-1) & 1]
        core = set(left) | {118-x for x in left}
        assert len(core) == 68 and {1, 117} <= core
        assert not any(p <= core for p in progressions)
        for x in set(range(1, 118)) - core:
            assert any(p <= core | {x} for p in progressions)
        print(*(-i for i in left), 0, file=stream)
        print("full mask (bit x for x):", sum(1 << x for x in core))
