"""Extend an even reflection-symmetric core by one unpaired point.

Inputs: progression length, interval length, odd target cardinality, solver
time limit in seconds, and optionally 'proof' to request a text LRAT trace.
"""
import os
from pathlib import Path
import subprocess
import sys

k, n, target, limit = map(int, sys.argv[1:5])
if k < 2 or not 1 <= target <= n or target % 2 == 0:
    raise ValueError("Expected a progression length >= 2 and an odd target in [1,n]")
directory = Path(os.environ.get("OUTPUT_DIR", "."))
directory.mkdir(parents=True, exist_ok=True)
solver = os.environ.get("CADICAL", "cadical")
core = target - 1
source = directory / f"orbit-{k}-{n}-{core}.cnf"
if not source.exists():
    subprocess.run([sys.executable, Path(__file__).with_name("orbits.py"),
                    str(k), str(n), str(core), str(limit)], check=True)
header, original = source.read_text().split("\n", 1)
_, _, variables, count = header.split()
variables, count = int(variables), int(count)

def orbit(x):
    return min(x, n + 1 - x)

# Reflect the whole set if necessary, putting its unpaired point z in the left half.
# It suffices to require one possible z. Each true selector independently
# represents a valid extension, even if the SAT assignment selects several.
selectors = range(1, n // 2 + 1)
rows = {tuple(variables + z for z in selectors)}
for z in selectors:
    rows.add((-variables - z, -orbit(z)))
for d in range(1, (n - 1) // (k - 1) + 1):
    for a in range(1, n - (k - 1) * d + 1):
        edge = [a + j * d for j in range(k)]
        for z in edge:
            if z <= n // 2:
                rows.add(tuple(sorted({-variables - z} | {-orbit(x) for x in edge if x != z})))

output = directory / f"singleton-{k}-{n}-{target}.cnf"
with output.open("w") as stream:
    print("p cnf", variables + n // 2, count + len(rows), file=stream)
    stream.write(original)
    for row in sorted(rows):
        print(*row, 0, file=stream)

if "emit" in sys.argv[5:]:
    print(output)
    sys.exit(0)
proof = "proof" in sys.argv[5:]
args = [solver, "-q", "-t", str(limit)]
if proof:
    args.extend(["--lrat", "--no-binary"])
args.append(output)
if proof:
    args.append(output.with_suffix(".lrat"))
with output.with_suffix(".out").open("w") as stream:
    status = subprocess.run(args, stdout=stream).returncode
if status == 10:
    selected = {int(i) for line in output.with_suffix(".out").read_text().splitlines()
                if line.startswith("v ") for i in line[2:].split() if int(i) > 0}
    reflected_core = {x for x in range(1, n + 1) if orbit(x) in selected}
    for z in selectors:
        if variables + z in selected:
            points = reflected_core | {z}
            assert len(points) == target
            assert not any(all(a+j*d in points for j in range(k))
                           for a in range(1, n+1) for d in range(1, (n-a)//(k-1)+1))
            print("witness:", *sorted(points))
print(output.name, status)
if status not in (10, 20):
    sys.exit(1)
