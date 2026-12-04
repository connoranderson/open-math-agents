#!/bin/bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
fc=${OMA_FC:?Set OMA_FC to the pinned formal-conjectures checkout}
bound=${1:-100000000}
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
python3 "$dir/build_certificate.py" "$bound" "$temp/Finite.lean" --block-size 512
cd "$fc"
export LEAN_NUM_THREADS=1
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$2:${LEAN_PATH:-}"
  lean -DwarningAsError=true --root="$1" -o "$2/CoreCheck.olean" "$1/CoreCheck.lean"
  lean -DwarningAsError=true --root="$1" -o "$2/Certificate.olean" "$1/Certificate.lean"
  lean -DwarningAsError=true --root="$1" "$1/Optimal.lean"
  lean -DwarningAsError=true --root="$1" "$1/DivisorPairs.lean"
  for part in "$2"/FiniteChunk*.lean; do
    echo "Checking $(basename "$part")"
    lean -DwarningAsError=true --root="$2" -o "${part%.lean}.olean" "$part"
  done
  lean -DwarningAsError=true --root="$2" "$2/Finite.lean"
' _ "$dir" "$temp"
