#!/usr/bin/env python3
"""Replay the archived modules independently against each OMA statement."""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
MODULES = [
    ('reductions/mo-117478.R1.lean', 'OMAReductions/R_mo_117478_R1', ['OMA.R_mo_117478_R1.main']),
    ('proofs/mo-117478.R1.H2.lean', 'UpstreamTangent', ['OMA.solution']),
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


FOLLOWUP_MODULES = [
    ('extras/ShellCapacity.lean', 'ShellCapacity',
     ['ExteriorShellCapacity.shell_lower', 'ExteriorShellCapacity.shell_attained']),
    ('rearrangement/EnergyMedian.lean', 'EnergyMedian',
     ['ExteriorMedian.median']),
    ('rearrangement/MedianBound.lean', 'MedianBound',
     ['ExteriorSharpness.favorable_side']),
    ('rearrangement/SmoothFold.lean', 'SmoothFold',
     ['ExteriorSmoothFold.energy_le']),
    ('rearrangement/FoldMoments.lean', 'FoldMoments',
     ['ExteriorSmoothFold.integral_fold_limit']),
    ('rearrangement/HalfSharpUpper.lean', 'HalfSharpUpper',
     ['ExteriorSmoothFold.half_upper']),
    ('rearrangement/HalfExact.lean', 'HalfExact',
     ['ExteriorSmoothFold.half_exact', 'ExteriorSmoothFold.half_least']),
    ('rearrangement/LevelMoments.lean', 'LevelMoments',
     ['ExteriorLevelMoments.compare_shell_moments', 'ExteriorLevelMoments.second_fourth_bounds', 'ExteriorLevelMoments.tendsto_shell_moment']),
    ('rearrangement/GeometricMoments.lean', 'GeometricMoments',
     ['ExteriorGeometricMoments.grid_ring_mass', 'ExteriorGeometricMoments.grid_layer_tendsto']),
    ('rearrangement/StrictSuperlevel.lean', 'StrictSuperlevel',
     ['ExteriorStrictSuperlevel.shell_radius_drop']),
    ('rearrangement/LevelSlab.lean', 'LevelSlab',
     ['ExteriorLevelSlab.slab_lower']),
    ('rearrangement/GeometricSlab.lean', 'GeometricSlab',
     ['ExteriorGeometricSlab.condenser_cost']),
    ('rearrangement/SmoothTransition.lean', 'SmoothTransition',
     ['ExteriorSmoothTransition.exists_step']),
    ('rearrangement/SmoothShell.lean', 'SmoothShell',
     ['ExteriorSmoothShell.energy']),
    ('rearrangement/AmbientShell.lean', 'AmbientShell',
     ['ExteriorSmoothShell.ambient_condenser']),
    ('rearrangement/ShellSum.lean', 'ShellSum',
     ['ExteriorSmoothShell.finite_shells']),
    ('rearrangement/ShellBudget.lean', 'ShellBudget',
     ['ExteriorGeometricSlab.finite_approximation']),
    ('rearrangement/ExteriorDistribution.lean', 'ExteriorDistribution',
     ['ExteriorDistribution.level_restrict']),
    ('rearrangement/Rearrangement.lean', 'Rearrangement',
     ['ExteriorRearrangement.finite_competitor', 'ExteriorRearrangement.approximate', 'ExteriorRearrangement.h2_of_level']),
    ('capacity/CapacityInput.lean', 'CapacityInput',
     ['ExteriorDistribution.RelativeSobolev', 'ExteriorDistribution.CutBound', 'ExteriorDistribution.LayerCapacity']),
    ('capacity/CapacityTransfer.lean', 'CapacityTransfer',
     ['ExteriorDistribution.sobolev_cut', 'ExteriorDistribution.differential_of_layer']),
    ('capacity/LayerRamp.lean', 'LayerRamp',
     ['ExteriorDistribution.exists_layer_ramp']),
    ('capacity/ThinLayer.lean', 'ThinLayer',
     ['ExteriorDistribution.exists_integral_layer_ramp', 'ExteriorDistribution.layerCapacity_of_cutBound']),
    ('capacity/LayerSobolev.lean', 'LayerSobolev',
     ['ExteriorDistribution.relativeSobolev_of_integratedIsoperimetry']),
    ('rearrangement/NegativeTest.lean', 'NegativeTest', ['ExteriorRescaling.negative_test']),
    ('rearrangement/LowerBound.lean', 'LowerBound', ['ExteriorSharpness.lower_test']),
    ('rearrangement/FullFromLevels.lean', 'FullFromLevels', ['ExteriorDistribution.full_from_levels']),
    ('capacity/FullFromGeometry.lean', 'FullFromGeometry',
     ['ExteriorDistribution.full_from_relative_sobolev', 'ExteriorDistribution.full_from_integrated_isoperimetry']),
    ('capacity/PerimeterInputs.lean', 'PerimeterInputs',
     ['ExteriorDistribution.integratedIsoperimetry_of_perimeter', 'ExteriorDistribution.relativeSobolev_of_perimeter']),
    ('capacity/VariationBudget.lean', 'VariationBudget',
     ['ExteriorDistribution.variation_band', 'ExteriorDistribution.derivative_variation_budget']),
    ('capacity/ExteriorIntegrationByParts.lean', 'ExteriorIntegrationByParts',
     ['ExteriorIntegrationByParts.exterior_integral_mul_trace', 'ExteriorIntegrationByParts.exterior_integral_mul_trace_le']),
    ('capacity/CoareaCutoff.lean', 'CoareaCutoff', ['ExteriorDistribution.coarea_cutoff']),
    ('capacity/FluxLimit.lean', 'FluxLimit', ['ExteriorDistribution.flux_threshold']),
    ('capacity/CoareaProof.lean', 'CoareaProof', ['ExteriorDistribution.relative_coarea']),
    ('capacity/FullFromIsoperimetry.lean', 'FullFromIsoperimetry',
     ['ExteriorDistribution.full_from_relative_isoperimetry']),
]

def module_plan(variant):
    if variant == 'independent':
        return INDEPENDENT_MODULES
    modules = [('statements/'+variant+'.lean', 'OMAStatements/S_mo_117478', [])] + MODULES
    if variant == 'smooth':
        modules += SMOOTH_MODULES
    return modules + FOLLOWUP_MODULES


def lean_environment(checkout, stage):
    library_paths = subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=checkout, text=True).strip()
    return os.environ | {'LEAN_PATH': os.pathsep.join([str(stage), library_paths]),
                         'LEAN_NUM_THREADS': '1'}


def check_module(checkout, stage, env, variant, spec):
    src, name, decls = spec
    path = (stage/name).with_suffix('.lean')
    path.parent.mkdir(parents=True, exist_ok=True)
    trailer = '\n' + '\n'.join('#print axioms '+d for d in decls) + '\n'
    path.write_bytes((ROOT/src).read_bytes() + trailer.encode())
    print(f'[{variant}] {src}', flush=True)
    result = subprocess.run(
        ['lean', '-j1', '--root='+str(stage), '-o', str(path.with_suffix('.olean')), str(path)],
        cwd=checkout, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end='', flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    for decl in decls:
        if f"'{decl}' does not depend on any axioms" in result.stdout.splitlines():
            continue
        reports = re.findall(r"^'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]",
                             result.stdout, re.MULTILINE)
        if not reports:
            raise ValueError('Missing axiom audit for '+decl)
        for report in reports:
            dependencies = {name.strip() for name in report.split(',')}
            if not dependencies.issubset(AXIOMS):
                raise ValueError(f'Unexpected axiom dependencies for {decl}: {sorted(dependencies)}')


def replay(checkout, variant):
    with tempfile.TemporaryDirectory(prefix='oma-exterior-'+variant+'-') as temp:
        stage = Path(temp)
        env = lean_environment(checkout, stage)
        modules = module_plan(variant)
        for spec in modules:
            check_module(checkout, stage, env, variant, spec)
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
