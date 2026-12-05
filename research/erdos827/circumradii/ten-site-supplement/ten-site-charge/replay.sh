#!/usr/bin/env bash
set -euo pipefail
case_dir="$(cd "$(dirname "$0")" && pwd)"
scratch="$(mktemp -d)"
echo "Replay outputs in $scratch"
cp "$case_dir"/*.cpp "$case_dir"/*.py "$scratch"/
cd "$scratch"
cxx="${CXX:-c++}"
"$cxx" -O3 -std=c++17 closedsearch.cpp -o closedsearch
"$cxx" -O3 -std=c++17 boundarysearch.cpp -o boundarysearch
./closedsearch 10 > closed10.txt
./boundarysearch 10 > boundary10.txt
python3 reconstruct.py closed
python3 reconstruct.py boundary
python3 boundaryfill.py
python3 closed_types.py
python3 type_check.py
"$cxx" -O3 -std=c++17 closedcover.cpp -o closedcover
for initial_type in 0 1 2 3 4; do ./closedcover "$initial_type"; done
