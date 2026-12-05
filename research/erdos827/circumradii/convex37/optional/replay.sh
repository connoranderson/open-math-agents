#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?Supply the Mathlib-built formal-conjectures checkout}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$fc"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$deps"
mkdir -p "$tmp/FormalConjectures/ErdosProblems"
lean -j1 -R "$fc" -o "$tmp/FormalConjectures/ErdosProblems/827.olean" "$fc/FormalConjectures/ErdosProblems/827.lean"
for m in Hyperbola HyperbolaGeometry HyperbolaPosition ConvexConicFour; do
    flags=(-j1)
    if [[ "$m" = ConvexConicFour ]]; then flags+=(-DwarningAsError=true); fi
    lean "${flags[@]}" -R "$src" -o "$tmp/$m.olean" "$src/$m.lean" | tee "$tmp/$m.log"
done
grep -Fx "'RectangularCircumradii.no_three_on_positive' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/ConvexConicFour.log"
