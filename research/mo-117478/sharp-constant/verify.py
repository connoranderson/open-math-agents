#!/usr/bin/env python3
"""Replay the archived modules independently against each OMA statement."""
import argparse
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
MODULES = [
    ('reductions/mo-117478.R1.lean', 'OMAReductions/R_mo_117478_R1', ['OMA.R_mo_117478_R1.main']),
    ('proofs/mo-117478.R1.H2.lean', 'TangentCaps', ['OMA.solution']),
    ('proofs/mo-117478.R1.H3.lean', 'LowerTestProof', ['OMA.solution']),
    ('reductions/mo-117478.R1.H1.R1.lean', 'OMAReductions/R_mo_117478_R1_H1_R1', ['OMA.R_mo_117478_R1_H1_R1.main']),
    ('proofs/mo-117478.R1.H1.R1.H1.lean', 'HalfSpaceProof', ['OMA.solution']),
    ('extras/ExteriorOrder.lean', 'ExteriorOrder', ['ExteriorOrder.test_integrable']),
    ('extras/SupportedTests.lean', 'SupportedTests', ['ExteriorSupported.supported_constants']),
    ('extras/TestClasses.lean', 'TestClasses', ['analytic_compact_test_vanishes','nonzero_smooth_compact_test']),
    ('radial/SobolevWitness.lean', 'SobolevWitness', ['ExteriorWholeSpace.compact_bound']),
    ('radial/WholeSpaceOrder.lean', 'WholeSpaceOrder', ['ExteriorWholeSpace.exists_least_admissibleAt']),
    ('radial/ExteriorCapOrder.lean', 'ExteriorCapOrder', ['ExteriorOrder.admissible_cap']),
    ('radial/RadialClass.lean', 'RadialClass', ['ExteriorRadial.admissibleAt_subset_radial']),
    ('radial/RadialTransport.lean', 'RadialTransport', ['ExteriorRadial.integral_transport']),
    ('radial/RadialEnergy.lean', 'RadialEnergy', ['ExteriorRadial.energy_transport']),
    ('radial/RadialSmooth.lean', 'RadialSmooth', ['ExteriorRadial.radial_bound']),
    ('radial/RadialAmbient.lean', 'RadialAmbient', ['ExteriorRadial.radial_ambient_bound']),
    ('radial/RadialDilation.lean', 'RadialDilation', ['ExteriorRadial.exterior_radial_subset_whole']),
    ('radial/RadialEquality.lean', 'RadialEquality',
     ['ExteriorRadial.radial_constants_eq', 'ExteriorRadial.exists_positive_common_radial']),
]
SMOOTH_MODULES = [
    ('radial/WholeSpace.lean', 'WholeSpace', ['ExteriorWholeSpace.admissible_pos']),
    ('radial/RadialSharp.lean', 'RadialSharp', ['ExteriorRadial.exists_positive_radial_bound']),
]
INDEPENDENT_MODULES = [
    ('extras/ShellCapacity.lean', 'ShellCapacity',
     ['ExteriorShellCapacity.shell_lower', 'ExteriorShellCapacity.shell_attained']),
]


def replay(checkout, variant):
    with tempfile.TemporaryDirectory(prefix='oma-exterior-'+variant+'-') as temp:
        stage = Path(temp)
        if variant == 'independent':
            modules = INDEPENDENT_MODULES
        else:
            modules = [('statements/'+variant+'.lean', 'OMAStatements/S_mo_117478', [])] + MODULES
            if variant == 'smooth':
                modules = modules + SMOOTH_MODULES
        for src, name, decls in modules:
            path = (stage/name).with_suffix('.lean')
            path.parent.mkdir(parents=True, exist_ok=True)
            data = (ROOT/src).read_bytes()
            # The archived source is copied byte-for-byte before adding read-only axiom audits.
            trailer = '\n' + '\n'.join('#print axioms '+decl for decl in decls)+'\n'
            path.write_bytes(data+trailer.encode())
            print(f'[{variant}] {src}', flush=True)
            result = subprocess.run(['lake','env','sh','-c',
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 --root="$1" -o "$2.olean" "$2.lean"',
                'verify-exterior', str(stage), str(path.with_suffix(''))], cwd=checkout,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end='', flush=True)
            if result.returncode:
                raise SystemExit(result.returncode)
            for decl in decls:
                prefix = f"'{decl}' depends on axioms: ["
                reports = [line for line in result.stdout.splitlines() if line.startswith(prefix)]
                if f"'{decl}' does not depend on any axioms" in result.stdout.splitlines():
                    continue
                if not reports:
                    raise ValueError('Missing axiom audit for '+decl)
                for report in reports:
                    axioms = set(report[len(prefix):-1].split(', '))
                    if not axioms.issubset(AXIOMS):
                        raise ValueError('Unapproved axiom dependencies in '+report)
        print(f'[{variant}] verified all {len(modules)} modules', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal-conjectures', default=os.environ.get('FORMAL_CONJECTURES'))
    parser.add_argument('--variant', choices=['both','landed','smooth','independent'], default='both')
    args = parser.parse_args()
    if not args.formal_conjectures:
        parser.error('set FORMAL_CONJECTURES or provide --formal-conjectures')
    checkout = Path(args.formal_conjectures).resolve()
    actual = subprocess.check_output(['git','rev-parse','HEAD'],cwd=checkout,text=True).strip()
    if actual != PIN:
        parser.error('required formal-conjectures commit is '+PIN+', found '+actual)
    variants = ['landed','smooth','independent'] if args.variant == 'both' else [args.variant]
    for variant in variants:
        replay(checkout,variant)
