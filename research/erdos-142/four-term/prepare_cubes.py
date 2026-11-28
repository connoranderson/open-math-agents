"""Expose already proved prefix units to the final cube refutations."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formula', type=Path)
parser.add_argument('state', type=Path)
parser.add_argument('directory', type=Path)
args = parser.parse_args()
state = json.loads(args.state.read_text())
lines = args.formula.read_text().splitlines()
_, _, variables, old_count = lines[0].split()
old_count = int(old_count)
assert old_count == len(lines)-1

def counter(prefix, threshold):
    pair = threshold**2+prefix if prefix < threshold else prefix**2+prefix+threshold
    return 2*pair+2

units = [(identifier, -counter(i,q)) for i,q,identifier in state['units'] if i]
args.directory.mkdir(exist_ok=True, parents=True)
cnf = args.directory/'base.cnf'
with cnf.open('w') as out:
    print('p cnf',variables,old_count+len(units),file=out)
    for line in lines[1:]: print(line,file=out)
    for _,lit in units: print(lit,0,file=out)
ids = list(range(1,old_count+1)) + [identifier for identifier,_ in units]
(args.directory/'map.txt').write_text('\n'.join(map(str,ids))+'\n')
print(state['next'])
