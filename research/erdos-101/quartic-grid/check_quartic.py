"""Rebuild the arithmetic quartic proof using the event's pinned Lean checkout."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODULES = ['RootLabel', 'Primitive', 'DivisorBound', 'Moments', 'Triples',
           'FourLines', 'Growth', 'Lower', 'Geometry', 'LocalField', 'LocalCRT',
           'Lift', 'Packing', 'HarmonicGain', 'LogLogGain', 'ExplicitGrid',
           'EuclideanBridge']
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
AXIOMS = '[propext, Classical.choice, Quot.sound]'

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    checkout = parser.parse_args().checkout.resolve()
    found = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout, text=True).strip()
    if found != PIN:
        raise ValueError('Expected formal-conjectures '+PIN+', found '+found)
    source = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='quartic-lean-') as tmp:
        build = Path(tmp)
        target = Path('FormalConjectures/ErdosProblems/101')
        (build/target.parent).mkdir(parents=True)
        subprocess.run(['lake','env','lean','-j1','--root='+str(checkout),'-o',
                        str((build/target).with_suffix('.olean')),
                        str((checkout/target).with_suffix('.lean'))], cwd=checkout, check=True)
        for name in MODULES:
            file = name+'.lean'
            body = (source/file).read_text()
            forbidden = re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b', body)
            if forbidden:
                raise ValueError(file+' contains '+forbidden[1])
            expected = re.findall(r'^#print axioms ([\w.]+)$', body, re.M)
            if not expected:
                raise ValueError('No theorem audit in '+file)
            shutil.copyfile(source/file, build/file)
            cmd = ['lake','env','sh','-c',
                   'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 --root="$1" -o "$1/$2.olean" "$1/$2.lean"',
                   'check-quartic',str(build),name]
            result = subprocess.run(cmd,cwd=checkout,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if result.returncode or 'warning:' in result.stdout or 'sorryAx' in result.stdout:
                raise RuntimeError(file+'\n'+result.stdout)
            for theorem in expected:
                target = "'"+theorem+"' depends on axioms: "+AXIOMS
                if target not in result.stdout.splitlines():
                    raise RuntimeError('Unexpected axiom report for '+theorem+'\n'+result.stdout)
            print(result.stdout.rstrip(),flush=True)
    print('Fresh build complete:',len(MODULES),'modules.',flush=True)

if __name__ == '__main__':
    main()
