#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?Supply the Mathlib-built formal-conjectures checkout}" && pwd)"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$fc"
deps="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$deps"
export LEAN_NUM_THREADS=1
mkdir -p "$tmp/FormalConjectures/ErdosProblems"
lean -R "$fc" -o "$tmp/FormalConjectures/ErdosProblems/827.olean" "$fc/FormalConjectures/ErdosProblems/827.lean"
while IFS= read -r mod; do
  mkdir -p "$(dirname "$tmp/$mod.olean")"
  lean -R "$src" -o "$tmp/$mod.olean" "$src/$mod.lean"
done < "$src/modules.txt"
