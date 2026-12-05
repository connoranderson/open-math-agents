# Ten-site poor-quartet bound

The computer-assisted proof gives at most 172 poor quartets among 210 candidates on any ten sites with no three collinear and no four concyclic. The mathematical argument and numeric scope at 57 sites are in [Proof.md](Proof.md).

Run `bash replay.sh` with a C++17 compiler and Python 3.10 or newer. The script prints the scratch path and runs three finite searches. The arithmetic is exact. This is a C++/Python certificate with a written mathematical reduction, separate from a Lean kernel proof.

The replay checked 250,800 partial closed configurations and 1,227,383 partial configurations with a triangular boundary, including the possibility of a diameter edge on the boundary. All 44 surviving nontrivial boundary candidates forced the supposedly open triangle back into their color. The final five cover branches examined 8,151 nodes. The proof uses the phase invariant developed in `PhaseChord` and `PhaseCollision` and the team's chord-pairing and orthocentric geometry. The triangle enumeration in this bundle is independent of external databases.

Run `shasum -a 256 -c SHA256SUMS` to verify the frozen files.
