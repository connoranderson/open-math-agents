"""Build an LRAT proof for a Lean-generated progression-free upper-bound CNF.

The two-column bounds file proposes an upper bound for each successive prefix.
An incorrect proposal fails its SAT proof. Each accepted prefix bound is lifted
into the original formula before it is used at a later prefix.
"""
from pathlib import Path
import argparse
import json
import hashlib
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formula', type=Path)
parser.add_argument('bounds', type=Path)
parser.add_argument('output', type=Path)
parser.add_argument('--length', required=True, type=int,
                    help='Length of the plain counter, or number of paired orbits')
parser.add_argument('--threshold', required=True, type=int)
parser.add_argument('--center', type=int,
                    help='Index of the pinned center variable for a grouped formula')
parser.add_argument('--cadical', required=True, type=Path)
parser.add_argument('--lift', required=True, type=Path)
parser.add_argument('--trim', type=Path, help='Optional local LRAT proof trimmer')
parser.add_argument('--seconds', default=600, type=int)
parser.add_argument('--stop', type=int, help='Stop after certifying this prefix')
args = parser.parse_args()
args.cadical = args.cadical.resolve()
args.lift = args.lift.resolve()
if args.trim is not None:
    args.trim = args.trim.resolve()

def counter(i, q):
    pair = q*q+i if i < q else i*i+i+q
    return 2*pair+2

def point(x):
    return 2*x+1

def varint(value):
    value = 2*abs(value)+(value < 0)
    result = bytearray()
    while value >= 128:
        result.append(128 | (value & 127))
        value >>= 7
    result.append(value)
    return bytes(result)

def addition(identifier, clause, hints):
    return (b'a' + varint(identifier) + b''.join(map(varint,clause)) + b'\0'
            + b''.join(map(varint,hints)) + b'\0')

directory = args.output
directory.mkdir(parents=True, exist_ok=True)
text = args.formula.read_text().splitlines()
root_clauses = [tuple(map(int, line.split()[:-1])) for line in text[1:]]
variable_limit = int(text[0].split()[2])
indices = {clause: i for i,clause in enumerate(root_clauses,1)}
threshold = args.threshold
goal_index = indices[(counter(args.length,threshold),)]
bounds = {}
for line in args.bounds.read_text().splitlines():
    if line.strip() and line.strip()[0].isdigit():
        values = line.split()
        bounds[int(values[0])] = int(values[1])

fingerprint = {
    'formula':hashlib.sha256(args.formula.read_bytes()).hexdigest(),
    'length':args.length, 'threshold':args.threshold, 'center':args.center,
}
state_file = directory/'state.json'
proof_file = directory/'combined.binlrat'
if state_file.exists():
    state = json.loads(state_file.read_text())
    prior = state['prefix']
    if state['fingerprint'] != fingerprint or state['bounds'] != [bounds[j] for j in range(1,prior+1)]:
        raise ValueError('Formula or certified prefix trajectory changed since the saved state')
    next_id = state['next']
    units = {(i,q):j for i,q,j in state['units']}
    merged = proof_file.open('r+b')
    merged.truncate(state['bytes'])
    merged.seek(state['bytes'])
else:
    prior = 0
    next_id = len(root_clauses)+1
    units = {(0,q):indices[(-counter(0,q),)] for q in range(1,threshold+1)}
    merged = proof_file.open('xb')

for i in range(prior+1, (args.stop or args.length)+1):
    started = time.monotonic()
    hi = bounds[i]
    prev = bounds.get(i-1,0)
    if not 0 <= hi < threshold or not prev <= hi <= prev+1:
        raise ValueError(f'Prefix {i} has invalid proposed trajectory {prev}, {hi}')
    first_id = next_id
    for q in range(hi+1,threshold+1):
        claimed = counter(i,q)
        predecessor = counter(i-1,q-1)
        if (i-1,q-1) in units:
            implication = indices[(-claimed,predecessor)]
            merged.write(addition(next_id, [-claimed], [implication, units[i-1,q-1]]))
            units[i,q] = next_id
            next_id += 1
            continue

        allowed = {point(x) for x in range(1,i+1)}
        if args.center is not None:
            allowed.add(point(args.center))
        allowed.update(counter(j,r) for j in range(i+1) for r in range(q+1))
        local = []
        identifiers = []
        for identifier, clause in enumerate(root_clauses,1):
            if identifier != goal_index and all(abs(x) in allowed for x in clause):
                local.append(clause)
                identifiers.append(identifier)
        for (j,r), identifier in units.items():
            if 0 < j < i and r <= q:
                local.append((-counter(j,r),))
                identifiers.append(identifier)
        local.append((claimed,))
        identifiers.append(0)

        local_cnf = directory/'local.cnf'
        local_lrat = directory/'local.binlrat'
        mapping = directory/'map.txt'
        with local_cnf.open('w') as out:
            print('p cnf', variable_limit, len(local), file=out)
            for clause in local:
                print(*clause,0,file=out)
        mapping.write_text('\n'.join(map(str,identifiers))+'\n')
        with (directory/'solver.log').open('w') as out:
            result = subprocess.run([args.cadical, '-q', '--lrat', '-t',
                                     str(args.seconds), local_cnf, local_lrat], stdout=out)
        if result.returncode != 20:
            raise SystemExit(f'No UNSAT proof at prefix {i}, threshold {q}; solver returned {result.returncode}')
        if args.trim is not None:
            trimmed = directory/'local-trim.binlrat'
            with trimmed.open('wb') as out:
                subprocess.run([args.trim,str(len(local)),local_lrat], stdout=out,
                               stderr=subprocess.DEVNULL,check=True)
            local_lrat = trimmed
        lifted = subprocess.run([args.lift,str(next_id),str(claimed),mapping,local_lrat],
                                stdout=merged,stderr=subprocess.PIPE,check=True)
        next_id, units[i,q] = map(int,lifted.stderr.split())

    merged.flush()
    state = {'prefix':i,'next':next_id,'bytes':merged.tell(),'fingerprint':fingerprint,
             'bounds':[bounds[j] for j in range(1,i+1)],
             'units':[[j,q,z] for (j,q),z in units.items()]}
    tmp = directory/'state.new.json'
    tmp.write_text(json.dumps(state))
    tmp.replace(state_file)
    print(i,hi,next_id-first_id,round(time.monotonic()-started,2),flush=True)

if (args.stop or args.length) == args.length:
    merged.write(addition(next_id,[],[goal_index,units[args.length,threshold]]))
merged.close()
