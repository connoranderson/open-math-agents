#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
base="${1:-$here/../ten-site-charge}"
tmp="$(mktemp -d)"
echo "Replay outputs in $tmp"
cp "$base"/*.py "$base"/*.cpp "$here"/*.py "$here"/*.cpp "$tmp"/
cd "$tmp"
cxx="${CXX:-c++}"
for alg in closedsearch boundarysearch boundary4search; do "$cxx" -O3 -std=c++17 "$alg.cpp" -o "$alg"; done
./closedsearch 10 > closed10.txt
./boundarysearch 10 > boundary10.txt
./boundary4search 10 > boundary4_10.txt
python3 reconstruct.py closed
python3 reconstruct.py boundary
python3 boundaryfill.py
python3 closed_types.py
python3 type_check.py
"$cxx" -O3 -std=c++17 closedcover_budget.cpp -o closedcover_budget
for i in 0 1 2 3 4; do ./closedcover_budget "$i" 9; done
python3 boundary4screen.py
python3 boundary4_types.py
"$cxx" -O3 -std=c++17 boundary4coverfast.cpp -o boundary4coverfast
for i in 6 7 8; do ./boundary4coverfast "$i"; done
