"""Run the Lean kernel over the finite certificate using a pinned Lake checkout."""
from pathlib import Path
import subprocess
import sys

source = Path(__file__).resolve().parent
checkout = Path(sys.argv[1]).resolve()
modules = sys.argv[2:] or ['Modular', 'Checks', 'Fast', 'Sphere', 'IntegerSeeds', 'ModularDigits', 'Finite']
for module in modules:
    print('Checking', module, flush=True)
    subprocess.run([
        'lake', 'env', 'sh', '-c',
        'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"',
        'lean-runner', str(source), module,
    ], cwd=checkout, check=True)
