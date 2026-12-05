# Rainbow five-point subsets with at least fifteen hull vertices

A **rainbow five** is a five-point set whose ten triangles have pairwise distinct circumradii. Among 57 points of the real plane in general position, at least 1,797 rainbow fives exist when at least fifteen sites lie on the convex hull. The two-layer calculation proves further cases, including fourteen outer and at least eleven second-layer vertices. The unrestricted 57-point question remains open. [Geometric proof and threshold table](HullFiftySeven.md)

Every counterexample on 57 points must satisfy a further restriction on its equal-radius triangles. For each apex and radius, form the graph whose edges join the remaining pairs of sites that complete a triangle of that radius. At least 3,610 qualifying apex–triangle incidences must lie on additional disjoint cycles of lengths five through ten in graphs with at least two qualifying cycles of these lengths. The qualification and the stronger estimate in terms of the number of poor quartets appear in the proof. [Link-component argument](ShortComponents.md)

## Replay

Run `python3 replay.py /absolute/path/to/formal-conjectures` with Python 3.10 or later. The checkout must have its pinned Mathlib built and its Lean toolchain installed. The script checks both Git revisions, verifies the file hashes, replays the integer and rational calculations, and compiles the three Lean modules into a new temporary directory. Running `python3 replay.py` alone performs the hash and arithmetic checks.

The Lean modules prove the graph-cut lemma, the bounds for the integer loss functions, and the arithmetic implications yielding the two main estimates. The geometric reductions, incidence decompositions and their links to the earlier circumradius results are written out in the two proofs. The two-layer certificate uses only Python's exact rational arithmetic.

The signed 58-point proof supplies the basic quartet shadow charge. The signed convex 37-point proof supplies the angular hull identity. The general-position hyperbola theorem and four-cycle analysis control the short-cycle contributions. [58-point count](https://github.com/connoranderson/open-math-agents/tree/ff9dcf1a30f7450fa20b4ab174813f4fc48730a5/research/erdos827/circumradii/fiftyeight) · [Convex 37-point proof](https://github.com/connoranderson/open-math-agents/tree/a1df32b13db2003daa0694866457059978307a8a/research/erdos827/circumradii/convex37)
