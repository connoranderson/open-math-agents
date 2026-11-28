#!/usr/bin/env bash
set -euo pipefail
if (( $# != 3 )); then
  echo 'usage: bash reproduce.sh formal-conjectures-checkout working-directory quick|full' >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
mode=$3
[[ $mode == quick || $mode == full ]]
cp "$src/../certified-upper/CertifiedUpper.lean" "$src/../certified-upper/Certify.lean" "$work/"
cp "$src/Chunked.lean" "$src/Four.lean" "$src/CheckLive.lean" "$work/"
cp "$src/compile_prefixes.py" "$src/cube_refute.py" "$src/prepare_cubes.py" "$src/prefix_bounds.txt" "$work/"
cd "$fc"
export WORK_DIR="$work"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$WORK_DIR:$LEAN_PATH"
  lean -R "$WORK_DIR" -o "$WORK_DIR/CertifiedUpper.olean" "$WORK_DIR/CertifiedUpper.lean"
  lean -R "$WORK_DIR" -o "$WORK_DIR/Chunked.olean" "$WORK_DIR/Chunked.lean"
  lean -R "$WORK_DIR" "$WORK_DIR/Four.lean"
  lean --run "$WORK_DIR/Certify.lean" emit center-in 143 4 28 "$WORK_DIR/in.cnf"
  lean --run "$WORK_DIR/Certify.lean" emit center-out 143 4 29 "$WORK_DIR/out.cnf"
'
[[ $mode == full ]] || exit 0
for program in symmetric_four lift_many trim_mmap frame_source; do
  c++ -O3 -std=c++20 "$src/$program.cpp" -o "$work/$program"
done
python3 "$src/verify_small.py" "$work/symmetric_four"
cadical=$(lake env sh -c 'command -v cadical')
"$work/symmetric_four" 143 57
"$work/symmetric_four" 143 58
"$work/symmetric_four" 142 58
set +e
"$cadical" -q --lrat "$work/in.cnf" "$work/in.binlrat"
sat_result=$?
set -e
[[ $sat_result == 20 ]]
python3 "$work/compile_prefixes.py" "$work/out.cnf" "$work/prefix_bounds.txt" "$work/series" \
  --length 71 --threshold 29 --center 72 --stop 70 --seconds 2400 --cadical "$cadical" \
  --lift "$work/lift_many" --trim "$work/trim_mmap"
next_id=$(python3 "$work/prepare_cubes.py" "$work/out.cnf" "$work/series/state.json" "$work/cubes")
python3 "$work/cube_refute.py" "$work/cubes/base.cnf" "$work/cubes/terminal" 3 5 7 \
  --mapping "$work/cubes/map.txt" --next "$next_id" --seconds 1800 --compressed --cadical "$cadical"
replay() {
  export ENDPOINT=$1 THRESHOLD=$2
  lake env bash -c '
    export LEAN_PATH="$WORK_DIR:$LEAN_PATH"
    lean --run "$WORK_DIR/CheckLive.lean" "center-$ENDPOINT" 143 4 "$THRESHOLD"
  '
}
{
  "$work/trim_mmap" 7343 "$work/in.binlrat" | "$work/frame_source" /dev/stdin
  python3 -c 'import sys; sys.stdout.buffer.write(bytes(4))'
} | replay in 28
{
  "$work/frame_source" "$work/series/combined.binlrat"
  zstd -q -dc "$work/cubes/terminal/combined.binlrat.zst" | "$work/frame_source" /dev/stdin
  python3 -c 'import sys; sys.stdout.buffer.write(bytes(4))'
} | replay out 29
