#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
shasum -a 256 -c SHA256SUMS
python3 check_counts.py
bash ten-site-charge/replay.sh
bash ten-site-170/replay.sh
if [ "$#" -eq 1 ]; then python3 lean/replay.py "$1"; fi
