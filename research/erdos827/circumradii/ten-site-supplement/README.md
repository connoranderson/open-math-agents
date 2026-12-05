# Forty rainbow quartets on ten planar sites

Let ten distinct points in the real plane have no three collinear and no four concyclic. At least 40 of their 210 four-point subsets have four pairwise distinct triangle circumradii.

The first finite calculation establishes 38 such quartets using closed monochromatic triangle components and components with a triangular boundary. The second raises this to 40 by classifying the exceptional four-cycle boundary. Both results combine a written geometric reduction with exhaustive C++17 and Python searches using exact arithmetic. [First proof](ten-site-charge/Proof.md) · [Refinement](ten-site-170/Proof.md)

For 57 sites, averaging the stronger local result bounds the number of poor quartets by 319,770. The chord bound already gives 43,092. The existing global charge yields at least one rainbow five-set at 42,196, leaving a deficit of 896. The numerical checks also record the consequences under an additional block-packing hypothesis. [Arithmetic checks](check_counts.py)

## Reproduce the finite proofs

Run `bash replay.sh` from this directory with a C++17 compiler, Python 3.10 or later, Bash and `shasum`. This verifies the file manifest, checks the arithmetic, and repeats both searches in fresh scratch directories. The two nested directories contain frozen inputs, reference transcripts, and source-level manifests. C++ handles signed incidence propagation and the final cover searches. Python reconstructs symbolic coordinates and tests exact linear constraints. No external dataset is an input.

## Reproduce the Lean lemmas

A separate Lean replay checks five phase identities used in the reduction, including equality of endpoint phases for a fully paired chord and equality of the two residual circumradii after canceling all matched observers. The finite ten-point case enumeration is written in C++ and Python.

Pass a built checkout of Google DeepMind's `formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` to `python3 lean/replay.py /absolute/path/to/formal-conjectures` or to the top-level shell script. It requires Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and their standard built library objects. The supplied 31 modules, including the original Erdős 827 statement, are recompiled sequentially into a fresh temporary directory. The statement source must match the pinned checkout byte-for-byte. These five audit targets use only `propext`, `Classical.choice` and `Quot.sound`. [Source and dependency order](lean/modules.txt) · [Replay script](lean/replay.py)

## Sources and credit

The research team's PhaseChord and PhaseCollision files provide the phase identity and the residual matching theorem. Their source closure includes ChordDirections, ChordWeak, the complex-plane geometry bridge, and the circumradius and chord-cap lemmas adapted from Mason Chambers's formalization. The finite component enumeration, exact coordinate reconstruction, and cover searches are contributed here. The starting Erdős problem, the earlier published argument by Martínez and Roldán-Pensado, and Lutz's triangulated-surface lists provide mathematical context. The enumeration independently covers edge-connected components even when a vertex link is disconnected. [Erdős 827](https://www.erdosproblems.com/827) · [Martínez and Roldán-Pensado](https://arxiv.org/abs/1402.6276) · [Lutz's tables](https://www3.math.tu-berlin.de/IfM/Nachrufe/Frank_Lutz/stellar/surfaces.html)
