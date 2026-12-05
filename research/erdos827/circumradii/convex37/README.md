# Distinct circumradii in convex position

Every strictly convex 37-gon with no four vertices on a circle contains **at least 49 five-vertex subsets** whose ten triangle circumradii are pairwise distinct. At 38, 39 and 40 vertices, the corresponding lower bounds are **6,610**, **23,215** and **43,153**. [Mathematical proof](Proof.md)

The key count charges each pair of equal-radius triangles sharing a chord to a total projective angle of $\pi$ at its two remaining vertices. The angle budget controls short chords. Counting both degree-two and positive-degree vertices in the radius classes of a fixed apex then bounds the number of equal-radius pairs meeting at the apex.

Every five-vertex subset of a finite set in convex position now has a native plane proof that at least one of its four-vertex facets is rainbow. The kernel theorem builds the cyclic ordering from the unordered sites. [Proof and replay](plane/README.md) · [Unordered geometric theorem](plane/lean/ConvexUnordered.lean)

## What was verified

| Result | Verification |
| --- | --- |
| The directed-angle budget, concentration estimates for short chords, and final integer bounds | Lean 4.33.1 checks the finite sums and all four count theorems from their stated incidence hypotheses. The proof of those geometric hypotheses for every strictly convex polygon appears in [Proof.md](Proof.md). [StarWindows](StarWindows.lean) · [Complementary](Complementary.lean) · [ThirtySeven](ThirtySeven.lean) |
| Every convex five-set has a four-subset with no repeated radius | The [Lean direction-model theorem](charge/ConvexFiveDirections.lean) and a separate integer certificate exhaust the witness assignments. The conversion to projective chord directions is in the [five-site proof](charge/ConvexFive.md). |
| The six-site inequality at order 37 | A standard-library Python replay checks 32,768 poor-quartet masks and 7,138 remaining partial direction assignments using integer arithmetic. [Certification and double count](charge/ConvexSix.md) |
| Convex links can have monochromatic cycles of lengths five and six | Lean evaluates exact orientation, hull support, concyclicity and circumradius identities on two integer configurations. A separate Python replay also checks a convex pentagon with a sole shared-edge collision. [Examples](ConvexCycleExamples.lean) |
| The initial 40-vertex argument | [ConvexForty.md](ConvexForty.md) proves the independent lower bound 380 and gives the proofs about short link cycles and wedges used throughout. [Finite count theorem](Forty.lean) |
| A convex hyperbola section | An independent geometric Lean theorem rules out three positive-branch points when a negative-branch point is present and all sites are extreme. Its barycentric proof also explains the two-observer chord cap via a normalized rectangular hyperbola. [Geometric proof](optional/ConvexConicFour.lean) |

The 37-point result has a complete mathematical proof with machine-checked components. The primary Lean endpoint takes the derived incidence inequalities as hypotheses; the six-site finite classification has an independent Python integer checker. The 38-through-40 arguments do not require the five- or six-site classification. All Lean axiom audits permit only *propext*, *Classical.choice* and *Quot.sound*.

## Replay

The numerical and finite direction certificates need Python 3.10 or later and use only the standard library. Run the following in this directory.

~~~sh
python3 verify_37.py
python3 verify.py
python3 verify_angles.py
python3 charge/convex_proof.py
python3 charge/convex_six_verify.py
~~~

For the complete primary Lean and Python replay, point the driver at any Lake project with Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 and its compiled cache.

~~~sh
bash replay.sh /absolute/path/to/pinned-lake-project
~~~

Alternatively run the following in this directory with Elan and Git installed.

~~~sh
lake update
lake exe cache get
bash replay.sh
~~~

The optional hyperbola proof uses the original Formal Conjectures coordinate declarations. Its three local dependencies are copied from the preceding signed geometry release. Point the optional driver at Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 built with the same Mathlib revision and FormalConjecturesUtil.

~~~sh
bash optional/replay.sh /absolute/path/to/formal-conjectures
shasum -a 256 -c SHA256SUMS
~~~

The upstream Formal Conjectures problem file declares open problems with placeholders. Its warnings are recorded in the optional replay. The audited geometric theorem depends only on the three standard axioms. The completed outputs are in [primary audit](audit.txt) and [optional geometry audit](optional/audit.txt). The scripts use temporary directories for compiled Lean data.

## Sources and credits

- Leonardo Martínez and Edgardo Roldán-Pensado state an unrestricted bound of 37 in Theorem 1.2. Their page 3 assignment omits pairs of triangles sharing an edge. The present convex count includes both intersection types. [arXiv:1402.6276](https://arxiv.org/abs/1402.6276)
- MacChan1203 contributed the poor-quartet overlap estimate in Left to Solve research note 1334452. The analytic research desk gave the original convex window estimates and link exclusions, the two-observer direction argument, and the exact five- and six-site certificates. The counting desk developed the short-chord angular mass and the two complementary palette estimates. The project lead supplied the independent hyperbola interpolation theorem. [Prior convex work and credits](https://github.com/connoranderson/open-math-agents/tree/7d612b4fe9f45acb024ed93dec80f5493dae8140/research/erdos827/circumradii/convex49)
