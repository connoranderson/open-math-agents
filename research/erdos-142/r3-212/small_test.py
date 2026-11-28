"""Regression test comparing the checker against direct subset enumeration."""
import itertools
import random
import subprocess
import sys
from pathlib import Path

checker = str(Path(sys.argv[1] if len(sys.argv) > 1 else "./checker").resolve())
rng = random.Random(1606)
domain = set(range(1, 213))


def free(points):
    return all((a + c) % 2 or (a + c) // 2 not in points
               for a, c in itertools.combinations(points, 2))


count = 0
for k in range(2, 10):
    inputs = []
    expected = []
    for i in range(20):
        active = set(rng.sample(range(1, 28), rng.randint(8, 19)))
        pins = set(rng.sample(sorted(active), rng.randint(0, 4)))
        excluded = domain - active
        fields = [i, len(pins), len(excluded), *sorted(pins), *sorted(excluded)]
        inputs.append(" ".join(map(str, fields)))
        needed = max(0, k - len(pins))
        expected.append(any(free(pins | set(rest)) for rest in
                            itertools.combinations(active - pins, needed)))
    run = subprocess.run([checker, str(k)], input="\n".join(inputs) + "\n",
                         capture_output=True, text=True, check=True)
    for row, truth in zip(run.stdout.splitlines(), expected, strict=True):
        assert row.split()[1] == ("SAT" if truth else "UNSAT")
        count += 1
print(f"Checked {count} finite positive and negative cases")
