"""Rebuild the combined certificates and audit the rational-exponent conclusions."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

def check_one(checkout, folder, name):
    cmd = ['lake', 'env', 'sh', '-c',
           'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 --root="$1" -o "$1/$2.olean" "$1/$2.lean"',
           'check-wroblewski', str(folder), name]
    result = subprocess.run(cmd, cwd=checkout, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or 'sorryAx' in result.stdout:
        raise RuntimeError(name+'\n'+result.stdout)
    if name in ('RefAll', 'All599'):
        namespace = 'Erdos142Graded' if name == 'RefAll' else 'Erdos142December'
        for theorem in ('all_sizes','one_based','uniform_erdos142'):
            line = "'"+namespace+"."+theorem+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in result.stdout.splitlines():
                raise RuntimeError('Missing clean axiom report for '+theorem+'\n'+result.stdout)
        print(result.stdout.rstrip(), flush=True)
    print('Checked', name, flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout',type=Path,help='Pinned formal-conjectures checkout with its Mathlib cache')
    parser.add_argument('base',type=Path,help='Signed parent wroblewski-proof source directory')
    parser.add_argument('partial',type=Path,help='Signed previous wroblewski-599-400 source directory')
    parser.add_argument('--jobs',type=int,default=1,help='Independent modules to compile concurrently')
    args=parser.parse_args()
    if args.jobs<1:parser.error('jobs must be positive')
    checkout=args.checkout.resolve()
    src=Path(__file__).resolve().parent
    sources={f.stem:f for f in args.base.glob('*.lean')}
    sources.update({f.stem:f for f in args.partial.glob('*.lean')})
    sources.update({f.stem:f for f in src.glob('*.lean')})
    for module in ("Sphere", "WeakSphere", "WeakSparse", "SparseCheck"):
        sources[module] = args.partial / (module + ".lean")
    names=set(sources)
    with tempfile.TemporaryDirectory(prefix='wroblewski-lean-') as tmp:
        folder=Path(tmp)
        pending={}
        for name in names:
            f=sources[name]
            shutil.copyfile(f,folder/f.name)
            imports=re.findall(r'^import ([A-Za-z0-9_]+)$',f.read_text(),re.M)
            pending[name]=set(imports)&names
        done=set()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            running={}
            while pending or running:
                for name in sorted(list(pending)):
                    if len(running)>=args.jobs:break
                    if pending[name]<=done:
                        running[pool.submit(check_one,checkout,folder,name)]=name
                        del pending[name]
                if not running:raise RuntimeError('Cyclic imports: '+str(pending))
                for task in wait(running,return_when=FIRST_COMPLETED)[0]:
                    task.result()
                    done.add(running.pop(task))
    if 'All599' not in done:raise RuntimeError('All599.lean missing')
    print('Fresh build complete:',len(done),'modules.',flush=True)

if __name__=='__main__':main()
