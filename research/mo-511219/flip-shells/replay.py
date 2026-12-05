"""Rebuild the proof with the pinned Lean and Mathlib using only the archived sources."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import tempfile

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout',type=Path,help='Built formal-conjectures checkout')
    parser.add_argument('--jobs',type=int,default=2)
    args = parser.parse_args()
    src = Path(__file__).resolve().parent
    fc = args.checkout.resolve()
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip() != '9097e2f90e66d2f6244209cb1c07f7120d17ec53':
        raise SystemExit('The checkout must be at commit 9097e2f90e66.')
    modules = (src/'modules.txt').read_text().splitlines()
    imports = {m:{s.replace('.','/') for s in re.findall(r'^import ([\w.]+)\s*$',(src/(m+'.lean')).read_text(),re.M)
                if not s.startswith('Mathlib')} for m in modules}
    assert set().union(*imports.values()) <= set(modules)
    paths = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=fc,text=True).strip()
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=args.jobs) as executor:
        env = os.environ | {'LEAN_PATH':tmp+os.pathsep+paths,'LEAN_NUM_THREADS':'1'}
        def build(m):
            out = Path(tmp)/(m+'.olean')
            out.parent.mkdir(parents=True,exist_ok=True)
            run = subprocess.run(['lean','-j1','-R',str(src),'-o',str(out),str(src/(m+'.lean'))],
                                 cwd=fc,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(run.stdout,end='',flush=True)
            if run.returncode or 'sorryAx' in run.stdout:
                raise RuntimeError('Lean did not verify '+m)
            if m == 'FirstThreeShells':
                assert "'PolygonShell.first_three' depends on axioms: [propext, Classical.choice, Quot.sound]" in run.stdout
        active, done = {}, set()
        while len(done)<len(modules):
            ready = [m for m in modules if m not in done and m not in active and imports[m]<=done]
            for m in ready[:args.jobs-len(active)]:
                active[m]=executor.submit(build,m)
            if not active:
                raise RuntimeError('unresolved module cycle')
            finished,_=wait(active.values(),return_when=FIRST_COMPLETED)
            for m,task in list(active.items()):
                if task in finished:
                    task.result()
                    done.add(m)
                    del active[m]
                    print(f'Checked {len(done)}/{len(modules)} {m}',flush=True)
    print('All proof modules passed.')

if __name__=='__main__':
    main()
