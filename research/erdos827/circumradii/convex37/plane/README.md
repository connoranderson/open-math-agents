# A rainbow quartet in every convex pentagon

Let $X$ be a finite set of plane points in general position, all of which are vertices of its convex hull. Every five-point subset $S$ of $X$ contains a four-point subset $Q$ whose four triangles have pairwise distinct circumradii. The final theorem uses the original Formal Conjectures declarations for the real Euclidean plane, general position, and distinct circumradii. [Endpoint](lean/ConvexUnordered.lean)

This establishes the five-site geometric input of the earlier convex 37-point proof directly in Lean. The six-site classification and the full 37-point counting argument retain the verification scope described in the [preceding release](../README.md).

## Proof

Choose a direction of projection taking distinct values on the sites. Only finitely many shears $x+t y$ fail this condition. Use the point of smallest projection as the starting vertex. The remaining four vertices have positive projected displacement and can be ordered by slope. No slopes coincide, by general position. If three slope-ordered sites failed to turn counterclockwise, the middle one would belong to the triangle spanned by the other two and the starting vertex. Positive barycentric weights for the two extreme rays give this contradiction explicitly. The construction works for any finite cardinality. [Barycentric argument](lean/ExtremeOrderGeometry.lean) · [Finite ordering](lean/ExtremeOrderFive.lean)

The chord lift assigns a symmetric real argument to each unoriented chord. At a fixed observing vertex the increment between the lines to two ordered vertices lies strictly between zero and $\pi$. The doubled complex phase of each argument is the normalized complex edge direction. A repeated circumradius across chord $ab$ equates the products of directions from $a$ and $b$ to the two observers. The two positive angular increments therefore sum to an integer multiple of $\pi$ strictly between zero and $2\pi$. Their sum is exactly $\pi$. The converse product used for the noncyclic rows would make four sites concyclic, which general position excludes. [Chord lift](lean/ConvexChordLift.lean) · [Phase and real-angle equations](lean/ConvexLiftRows.lean)

These identities instantiate all 30 noncyclic rows and 30 strict angle rows of the five-vertex direction model. A poor quartet admits one of six possible shared-edge witnesses. If all five quartets were poor, those witnesses would contradict the previously verified finite direction certificate. The project-facing result then restricts an arbitrary extreme set to its selected five vertices. [Model adapter](lean/ConvexFiveModel.lean) · [Witness extraction](lean/ConvexFivePlane.lean) · [Counterclockwise pentagon](lean/ConvexPentagonGeometry.lean)

## Reproduce the kernel check

Use Lean 4.33.1 and a Formal Conjectures checkout at revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with its pinned Mathlib and compiled FormalConjecturesUtil. The script compiles the original problem declaration and all 37 local modules into a new temporary directory and audits seven endpoints. The eight new modules treat warnings as errors.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 verify_inheritance.py
bash replay.sh /absolute/path/to/formal-conjectures
~~~

The directory [inherited](inherited) contains the 29 source files used from prior signed releases. The [inheritance manifest](inheritance.tsv) records their original paths, Git blob IDs and SHA256 digests at commit 3bd5e2144f09cda79d5fd4a0afdce69fa564b103. To verify the same original bytes against a local Git checkout, run the following.

~~~sh
python3 verify_inheritance.py /absolute/path/to/geometry-repository
~~~

The [dependency order](modules.tsv) and [completed kernel audit](audit.txt) record the replay. The seven endpoints admit only the ordinary Lean axioms propext, Classical.choice and Quot.sound. The Formal Conjectures problem file declares other open problems with placeholders; its statements are audited transitively through the proved endpoints.

The analytic research desk developed the five-site direction certificate and the geometric chord-product method arose from the earlier project on Erdős 827. The coordinating desk supplied the increasing chord lift. The counting desk formalized the plane-to-certificate adapter and the extremal ordering argument. [Preceding signed geometric and certificate release](https://github.com/connoranderson/open-math-agents/tree/a1df32b13db2003daa0694866457059978307a8a/research/erdos827/circumradii/convex37)
