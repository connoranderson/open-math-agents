# The fourth shell of the associahedron

For a triangulation $T$ of a convex polygon let $s_k$ count triangulations at flip distance exactly $k$ from $T$. For every polygon of size $n\ge3$, the fourth-shell inequality $s_3s_5\le s_4^2$ holds. For every $n\ge7$, the inequality is strict for every root. Six labelled hexagon triangulations attain equality. The proof includes the exact fifth-shell expansion, all eleven octagon profiles, and the finite cases. [Mathematical proof and verification scopes](FourthShellProof.md) · [Lean endpoint audits](FourthArchiveAudit.lean)

Sudharsan Rajendiran posed the general question and established the first-shell inequality. Manolosake proved the second-shell inequality and eventual strictness for any fixed shell. Qingzhumengxiao gave the third-shell proof and checker. Their results and the signed first-three-shell archive supply the earlier counts used here. [Original MathOverflow question](https://mathoverflow.net/questions/511219/is-the-distance-sequence-of-an-associahedron-log-concave) · [Left to Solve discussion](https://lefttosolve.com/p/mo-511219) · [Published third-shell proof](https://isitsolved.com/journal/2612.00723/strict-log-concavity-at-the-third-flip-distance-shell) · [First three shells, signed source](https://github.com/connoranderson/open-math-agents/tree/d67742eb544797fd3c7474dd84e2fdfd8ff37c79/research/mo-511219/flip-shells)

## Reproduce the verification

Use a built checkout of Google's `formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The following command checks the source inventory, rebuilds the Lean modules against the pinned libraries, audits the listed endpoints, and compares a fresh exhaustive C++ traversal with the exact published minima for polygons of sizes 3 through 16. [Ordered source list](modules.txt) · [Module graph and hashes](manifest.json) · [C++ checker](fourth_small_polygons.cpp) · [Exact finite results](fourth-small-polygons.log)

```sh
python3 replay.py /path/to/formal-conjectures --bfs
```

To resume an interrupted build or reuse matching ancestors across archive revisions, pass `--cache /path/to/dedicated-cache`. Start with an empty directory. A source change or a change to any transitive import invalidates the affected compiled modules. The cache stores Lean objects and local replay records. An audit of the final imported declarations runs on every invocation. Pass `--receipt /path/to/receipt.json` for a machine-readable result.

The two project declaration files are the exact copies already used in the signed first-three-shell archive. They contain the original definitions of triangulations, flip distance and the shells, with the upstream unfinished all-shell conjecture omitted. The fourth-shell proof uses the three standard Lean axioms `propext`, classical choice and `Quot.sound`.

## All-polygon Lean endpoints

`PolygonShell.fourth_all` proves the weak inequality and universal strictness from seven vertices. `PolygonShell.fourth_equality_iff` characterizes equality precisely for polygons with at most five vertices and for hexagon fans. A fan has a vertex incident to every internal diagonal. There are six such labelled hexagon triangulations. `PolygonShell.fourth_strict_iff_occupied` identifies strictness with a nonempty fourth shell. `PolygonShell.first_four` combines the inequalities at distances one through four for every root. [All-polygon theorems](FourthShellAll.lean) / [Hexagon classification](FourthEquality.lean)
