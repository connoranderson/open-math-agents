#!/bin/bash
set -eu
audit_dir=$(cd "$(dirname "$0")" && pwd)
fc=${OMA_FC:-"$audit_dir/../../../../formal-conjectures"}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$fc"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
export LEAN_NUM_THREADS=1
lake env bash -c '
  set -eu
  export LEAN_PATH="$2:${LEAN_PATH:-}"
  lean -DwarningAsError=true --root="$1" -o "$2/SquareOrbitAverage.olean" "$1/SquareOrbitAverage.lean"
  lean -DwarningAsError=true --root="$1" "$1/SquareFixedPoints.lean"
  lean -DwarningAsError=true --root="$1/.." -o "$2/CountFibers.olean" "$1/../CountFibers.lean"
  lean -DwarningAsError=true --root="$1" "$1/WeightedQuasipolynomial.lean"
  lean -DwarningAsError=true --root="$1/.." "$1/../Prism.lean"
  lean -DwarningAsError=true --root="$1/.." "$1/../AffinePeriod.lean"
' _ "$audit_dir" "$out"
