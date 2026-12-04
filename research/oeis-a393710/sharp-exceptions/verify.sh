#!/bin/sh
set -eu
: "${FORMAL_CONJECTURES:?Set FORMAL_CONJECTURES to a prepared formal-conjectures checkout}"
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
fc_dir=$(CDPATH='' cd -- "$FORMAL_CONJECTURES" && pwd)
expected=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[ "$(git -C "$fc_dir" rev-parse HEAD)" = "$expected" ] || { echo 'Please use the formal-conjectures commit from README.md' >&2; exit 1; }
build_dir=$(mktemp -d)
printf 'Build directory: %s\n' "$build_dir"
cd "$source_dir"
mkdir "$build_dir/OMAStatements" "$build_dir/OMAReductions"
cp OMAStatements/*.lean "$build_dir/OMAStatements/"
cp OMAReductions/*.lean "$build_dir/OMAReductions/"
cp ./*.lean "$build_dir/"
cd "$fc_dir"
for module in OMAStatements/S_oeis_a393710 A393710NearSquares OMAReductions/R_oeis_a393710_R1 A393710Window A393710Squarefree Audit; do
    lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 --root="$1" -o "$1/$2.olean" "$1/$2.lean"' verify "$build_dir" "$module"
done
cd "$source_dir"
"${CXX:-c++}" -std=c++17 -O3 scan_even.cpp -o "$build_dir/scan_even"
"$build_dir/scan_even" > "$build_dir/scan-result.txt"
diff -u expected-scan.txt "$build_dir/scan-result.txt"
cat "$build_dir/scan-result.txt"
