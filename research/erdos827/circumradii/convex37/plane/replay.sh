#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?Supply the pinned, Mathlib-built Formal Conjectures project}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=1
cd "$fc"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$deps"
lake env lean --version
mkdir -p "$work/FormalConjectures/ErdosProblems"
lean -j1 -R "$fc" -o "$work/FormalConjectures/ErdosProblems/827.olean" "$fc/FormalConjectures/ErdosProblems/827.lean" > "$work/upstream.log"
while IFS=$'\t' read -r module path; do
  rel=${module//./\/}
  mkdir -p "$(dirname "$work/$rel.olean")"
  flags=(-j1)
  root="$src/inherited"
  if [[ "$path" == lean/* ]]; then
    root="$src/lean"
    flags+=(-DwarningAsError=true)
  fi
  if ! lean "${flags[@]}" -R "$root" -o "$work/$rel.olean" "$src/$path" > "$work/module.log" 2>&1; then
    cat "$work/module.log" >&2
    exit 1
  fi
  printf 'Compiled %s\n' "$module"
done < "$src/modules.tsv"
cat > "$work/Audit.lean" <<'LEAN'
import ConvexUnordered

/-! Audit of the unordered convex-pentagon consequences. -/

#print axioms ConvexFiveDirections.good_quartet
#print axioms ConvexChordLift.ordered
#print axioms ConvexFivePlane.rainbow_pentagon
#print axioms ConvexFiveOrder.ordered_vertices
#print axioms ConvexFiveOrder.ordered_five
#print axioms ConvexFivePlane.unordered_five
#print axioms ConvexFivePlane.any_five
LEAN
lean -j1 -DwarningAsError=true -R "$work" "$work/Audit.lean" | tee "$work/audit"
python3 - "$work/audit" <<'PY'
from pathlib import Path
import re,sys
log=Path(sys.argv[1]).read_text()
rows=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log)
expected={"ConvexFiveDirections.good_quartet","ConvexChordLift.ordered","ConvexFivePlane.rainbow_pentagon",
          "ConvexFiveOrder.ordered_vertices","ConvexFiveOrder.ordered_five","ConvexFivePlane.unordered_five","ConvexFivePlane.any_five"}
if {name for name,_ in rows}!=expected or any(set(a.strip() for a in axs.split(","))-{"propext","Classical.choice","Quot.sound"} for _,axs in rows):
    raise SystemExit("Unexpected declaration or axiom")
print("Seven endpoint axiom audits passed.")
PY
