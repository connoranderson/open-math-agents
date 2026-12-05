# The first three flip-distance shells of a polygon

Let $s_k(T)$ be the number of triangulations of a convex $n$-gon at flip distance $k$ from triangulation $T$. For every $n\ge3$, every starting triangulation, and $1\le k\le3$, Lean proves
\[
s_{k-1}(T)s_{k+1}(T)\le s_k(T)^2.
\]
The inequality is strict exactly when $n\ge k+3$. The theorem quantifies over maximal sets of pairwise noncrossing diagonals using the flip graph from the project statement. [Combined theorem](FirstThreeShells.lean) · [Polygon and graph definitions](OMAStatements/S_mo_511219.lean)

| Shell | Strict from | Lean proof |
| --- | ---: | --- |
| 1 | Quadrilaterals | [First-shell counts](FirstShell.lean) |
| 2 | Pentagons | [Second-shell inequality and equality cases](StrictSecondShell.lean) |
| 3 | Hexagons | [Third-shell inequality](ThirdShellAll.lean) · [Equality cases](FirstThreeShells.lean) |

Sudharsan Rajendiran posed the general question and gave the first-shell inequality. In the project discussion, manolosake proved the second-shell inequality and eventual strict log-concavity for each fixed shell. The third-shell result is due to qingzhumengxiao, who published its statement, proof, and exact checker on December 2, 2026. This archive formalizes those three comparisons. The general question ranges over all shells. [Original question](https://mathoverflow.net/questions/511219/is-the-distance-sequence-of-an-associahedron-log-concave) · [Project discussion](https://lefttosolve.com/p/mo-511219) · [Published third-shell argument](https://isitsolved.com/journal/2612.00723/strict-log-concavity-at-the-third-flip-distance-shell)

## How the third-shell proof works

If a target triangulation omits $r$ of the starting diagonals, reaching it requires at least $r$ flips. Cutting both triangulations along their common diagonals splits the remaining distance into a sum of distances on smaller polygons. This reduces the third-shell comparison to local counts on polygons through the heptagon. Lean verifies the metric decomposition and the local counts. [Distance on a common face](CutDistance.lean) · [Hexagons](HexagonShellTable.lean) · [Heptagons](HeptagonShellTable.lean)

The dual of a triangulation is a tree of maximum degree three. Its edges correspond to the original diagonals. Intersecting replacement diagonals correspond to incident tree edges. The proof uses this correspondence to count the three-edge paths and stars that contribute to the shell sizes. A path support in a tree determines exactly two ordered pairs of endpoints. The degree and path bounds turn the geometric problem into an integer inequality. [Dual tree](DualTree.lean) · [Incidence correspondence](DualLineGraph.lean) · [Path counts](TreeShapeCounts.lean) · [Degree bounds](DualBudget.lean)

For three through nine original diagonals the arithmetic proof checks all admissible integer parameters. From ten diagonals onward it checks polynomial coefficients at the endpoints of the admissible intervals. Both arguments run in Lean's kernel. [Small ranks](ThirdShellSmall.lean) · [Polynomial proof](ThirdShellScalar.lean)

## Replay

Use a Mathlib-built checkout of Google's `formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. From this directory run

```sh
python3 replay.py /path/to/formal-conjectures
```

The script builds all 126 modules into a fresh temporary directory. It verifies that the final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The definitions copied from the upstream statement and reduction omit their final declarations about the all-shell question. [Replay script](replay.py) · [Module list](modules.txt)

The project's local submission checker also accepted the standalone third-shell proof with SHA-256 `ce9b891712c5dc562cbe4e379255e0499e56eb80782c08646904fa48fb6d30d1`. That single-file version targets the project's reduction chain. This archive can be replayed independently of the submission queue.
