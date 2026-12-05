#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
deps="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$build:$deps"
mkdir -p "$build/OMAStatements" "$build/OMAReductions"
for leaf in OMAStatements/S_mo_325886 OMAReductions/R_mo_325886_R1; do
  cp "$here/upstream/$leaf.lean" "$build/$leaf.lean"
  lean -R "$build" -o "$build/$leaf.olean" "$build/$leaf.lean"
done
for module in ScalarEulerProduct OriginalMatrixLimit; do
  cp "$here/$module.lean" "$build/$module.lean"
  echo '#print axioms OMA.solution' >> "$build/$module.lean"
  lean -R "$build" -o "$build/$module.olean" "$build/$module.lean"
done
