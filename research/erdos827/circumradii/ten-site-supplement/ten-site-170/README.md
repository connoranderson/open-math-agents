# Forty nonpoor quartets on ten sites

Among any ten distinct points in the real plane with no three collinear and no four concyclic, at least 40 of the 210 quartets have four distinct triangle circumradii. The mathematical reduction and its quantitative scope at 57 sites are in [Proof.md](Proof.md). This result uses an exhaustive computer search with exact arithmetic. The finite search has a fresh C++17 and Python replay.

Place this folder alongside the [172-quartet package](../ten-site-charge/README.md), or pass that folder as the argument to `bash replay.sh`. The scripts require a C++17 compiler and Python 3.10 or later. The reference transcript is [replay.log](replay.log). Check the extension files with `shasum -a 256 -c SHA256SUMS`. The base package manifest has SHA-256 `dbdd988baa023ef3dddf28d27d291293394825ee3c99c4608bc4f0e3592657f0`.
