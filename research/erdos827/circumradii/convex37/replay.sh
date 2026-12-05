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
  export LEAN_PATH="$out:$LEAN_PATH"
  mkdir -p "$out/charge"
  for module in HullWindows ObserverWindows PaletteForty Forty ConvexCycleExamples StarWindows Complementary ThirtySeven charge/ConvexFiveDirections; do
    lean -j1 -DwarningAsError=true -R "$source_dir" -o "$out/$module.olean" "$source_dir/$module.lean"
  done
' _ "$bundle" "$work" | tee "$work/audit"
python3 - "$work/audit" <<'PY'
import re,sys
from pathlib import Path
allowed={'propext','Quot.sound','Classical.choice'}
expected={
'HullWindows.interior_bound','HullWindows.hull_bound','HullWindows.diameter_bound',
'ConvexRainbow.observer','ConvexRainbow.halfplane_sign','ConvexRainbow.opposite_centers',
'ConvexRainbow.local_hinge','ConvexRainbow.cumulative','ConvexRainbow.chord_prefix',
'ConvexRainbow.palette_forty','ConvexRainbow.rainbow_forty','ConvexRainbow.forty_from_counts',
'ConvexRainbow.Examples.five_cycle','ConvexRainbow.Examples.six_cycle',
'ConvexRainbow.cyclic_windows','ConvexRainbow.angular_count',
'ConvexRainbow.local_support','ConvexRainbow.complementary','ConvexRainbow.path_three_lower',
'ConvexRainbow.hinge_from_rows','ConvexRainbow.score_bound','ConvexRainbow.effective_thirty_seven',
'ConvexRainbow.rich_budget','ConvexRainbow.thirty_seven','ConvexRainbow.thirty_eight',
'ConvexRainbow.thirty_nine','ConvexRainbow.forty_enhanced','ConvexFiveDirections.good_quartet'}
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
export PYTHONDONTWRITEBYTECODE=1
python3 "$bundle/verify.py"
python3 "$bundle/verify_37.py"
python3 "$bundle/verify_angles.py"
(cd "$bundle/charge" && python3 convex_proof.py && python3 convex_six_verify.py)
