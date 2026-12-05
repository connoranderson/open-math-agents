#!/usr/bin/env bash
# Run from a Lean project with the pinned Mathlib toolchain already installed.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
deps="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$build:$deps"
for name in HuchtKernel KernelPowerSeries OriginalKernel KernelSymmetry HuchtAlternant HuchtHook HuchtIndices HuchtParity HuchtMinor HallNorm EulerProduct Quartic; do
  lean -R "$src" -o "$build/$name.olean" "$src/$name.lean"
done
