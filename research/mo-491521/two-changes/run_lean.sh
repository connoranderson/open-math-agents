#!/usr/bin/env bash
set -euo pipefail
archive=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "${1:?Pass the pinned formal-conjectures checkout}" && pwd)
expected=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal" rev-parse HEAD)" = "$expected"
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/OMAStatements" "$stage/OMAReductions"
export LEAN_NUM_THREADS=1
cd "$formal"
# Prioritize the freshly compiled project modules over any existing checkout artifacts.
dependencies=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$stage:$dependencies"
lean -R "$archive/upstream" -o "$stage/OMAStatements/S_mo_491521.olean" \
  "$archive/upstream/OMAStatements/S_mo_491521.lean"
lean -R "$archive/upstream" -o "$stage/OMAReductions/R_mo_491521_R2.olean" \
  "$archive/upstream/OMAReductions/R_mo_491521_R2.lean"
for module in TwoChanges SharpProfile Geometry BalancedExchange AlternatingExchange SecondHighExchange LowExchange; do
  lean -R "$archive" -o "$stage/$module.olean" "$archive/$module.lean"
done
