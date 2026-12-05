#!/usr/bin/env bash
set -euo pipefail
bundle="$(cd "$(dirname "$0")" && pwd)"
project="$(cd "${1:-$bundle}" && pwd)"
expected=0df444a360eaa60ab8c11dca51a86af692955474
package="$project/.lake/packages/mathlib"
if [ ! -d "$package/Mathlib" ] && [ -d "$project/Mathlib" ]; then
  package="$project"
fi
if [ ! -d "$package/Mathlib" ]; then
  echo "An initialized Lake project with Mathlib is required. See README.md." >&2
  exit 1
fi
if [ "$(git -C "$package" rev-parse HEAD)" != "$expected" ]; then
  echo "The Mathlib checkout does not match $expected." >&2
  exit 1
fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$project"
lake env lean --version | tee "$work/version"
grep -q 'version 4.33.1,' "$work/version"
lake env bash -euo pipefail -c '
  source_dir=$1
  out=$2
  for module in HullWindows DiskLevels CycleStrips Convex49Count SharedEdgeGap; do
    lean -j1 -DwarningAsError=true -R "$source_dir" -o "$out/$module.olean" "$source_dir/$module.lean"
  done
' _ "$bundle/lean" "$work" | tee "$work/audit"
python3 - "$work/audit" <<'PY'
import re,sys
from pathlib import Path
allowed={'propext','Quot.sound','Classical.choice'}
expected={
'HullWindows.interior_bound','HullWindows.hull_bound','HullWindows.diameter_bound',
'DiskLevels.weighted_hinge','DiskLevels.triangle_weight','DiskLevels.cyclic_jump',
'CycleStrips.equal_strips','CycleStrips.strip_status',
'Convex49Count.deletion_row','Convex49Count.numerator_exact','Convex49Count.aggregate_exact','Convex49Count.palette',
'Convex49Count.chord_total','Convex49Count.rainbow','SharedEdgeGap.pair_classification',
'SharedEdgeGap.sole_shared_edge','SharedEdgeGap.quartets'}
log=Path(sys.argv[1]).read_text()
seen=set()
for n,dependencies in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    names={v.strip() for v in dependencies.split(',') if v.strip()}
    if not names<=allowed:
        raise SystemExit(f'Unexpected axioms for {n}: {names-allowed}')
    seen.add(n)
for n in re.findall(r"'([^']+)' does not depend on any axioms",log):
    seen.add(n)
if seen!=expected:
    raise SystemExit(f'Unexpected audit declarations: {seen^expected}')
print(f'{len(seen)} declarations passed the axiom audit.')
PY
python3 "$bundle/verify.py"
