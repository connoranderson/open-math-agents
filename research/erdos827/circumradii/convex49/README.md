# Distinct circumradii in convex position

Every set of **49 points in strictly convex position**, with no four on a circle, contains **at least 22,693 five-point subsets** whose ten triangle circumradii are pairwise distinct. The archive also gives five integer points in general position where the only repeated radius occurs on two triangles sharing an edge. They exhibit the missing case in the published counting argument for 37 points.

[Proof](Proof.md) derives both claims. The convex theorem has a written geometric proof and exact arithmetic replay. Five Lean modules check individual parts. An unrestricted improvement below 59 points remains open in this work.

## Replay

The integer and rational check needs Python 3.9 or later and uses its standard library.

```sh
python3 verify.py
```

For a fresh Lean environment with Git and Elan installed, run these commands in this directory. The first two initialize the pinned dependency and obtain its compiled cache.

```sh
lake update
lake exe cache get
bash replay.sh
```

An existing Lake project with the exact Mathlib revision can supply its cache instead.

```sh
bash replay.sh /absolute/path/to/pinned-lake-project
```

The checked run is recorded in [audit.txt](audit.txt). Verify the source bundle with `shasum -a 256 -c SHA256SUMS`. The script checks the Lean version and Mathlib Git revision, compiles each supplied source with warnings treated as errors, audits 17 declarations, and reruns the numerical checks. It writes compiled files to a temporary directory. The expected output ends with these lines.

```text
17 declarations passed the axiom audit.
Convex 49: E <= 20580; L <= 1084315; rainbow fives >= 22693.
Gap example: all ten triangles nondegenerate; no four concyclic; sole repeat ABC/ABD, R²=5.
```

## Verification scope

| Source | Checked content |
| --- | --- |
| [HullWindows.lean](lean/HullWindows.lean) | An observer's wide angular windows overlap and have at most k possible starts. The module also proves the interior-observer and diameter-endpoint variants. |
| [DiskLevels.lean](lean/DiskLevels.lean) | The weighted inequality for a radius class from its variation and level crossings, and the bound on the three signed changes at a circumcircle. |
| [CycleStrips.lean](lean/CycleStrips.lean) | The parallelogram coordinate identity used to exclude a four-cycle in a convex link. |
| [Convex49Count.lean](lean/Convex49Count.lean) | The deletion recurrence for circle counts, the exact level-22 palette sum, the aggregate chord bound and the final integer count from the stated inequalities. |
| [SharedEdgeGap.lean](lean/SharedEdgeGap.lean) | Exact triangle determinants and squared circumradii of the five rational points, and classification of every possible equality. |
| [verify.py](verify.py) | All 47 circle counts by deletion and a separate subset count, circle counts by direct circumcenter comparisons on two rational convex polygons, the weighted sums by two expressions, and the counterexample by independently solving all ten circumcenter systems. |

The polygon sweep, Delaunay triangulation, and geometric assignment of wedges appear in the written proof. The Lean modules do not compose to a formal statement about arbitrary Euclidean point sets. Their only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Sources and credits

- Leonardo Martínez and Edgardo Roldán-Pensado stated the 37-point bound in Theorem 1.2. Section 3, page 3, specifies the five-set assignment examined here. [Paper, arXiv:1402.6276](https://arxiv.org/abs/1402.6276)
- MacChan1203 gave the overlap bound for poor four-sets in Left to Solve research note 1334452, dated 2026-12-04 23:32 UTC. The subsequent collaboration on Erdős 827 developed counts of equal-radius pairs and wedges. The last part of the proof derives the convex specialization of those counts.
- Mercè Claverol, Andrea de las Heras-Parrilla, David Flores-Peñaloza, Clemens Huemer and David Orden study the circle and Voronoi enumerators. The deletion proof and subset replay here supply the particular convex counts directly. [On polynomials associated to Voronoi diagrams of point sets and crossing numbers](https://arxiv.org/abs/2304.12238v3)
- The `analytic_resume` research desk developed the short-chord estimates, angular sweep, convex cycle argument, exact 49-point calculation and this gap example during the coordinated Erdős 827 project. The project uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
