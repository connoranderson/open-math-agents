# Five points with distinct circumradii

**The checked bounds are $11 \le n_5 \le 59$.** Every 59-point set in the Euclidean plane with no three collinear and no four concyclic contains five points whose ten triangles have pairwise distinct circumradii. The ten-point example below gives the lower bound. [59-point theorem](FiftyNineFull.lean) · [Counting argument](FiftyNineProof.md)

The 59-point proof refines the 60-point count with a finite inequality on the 84 triples of a nine-point set. Both proofs use the 25-point rectangular-hyperbola theorem below to control repeated witnesses. [Finite expansion bound](Erdos827Bound/JohnsonExpansion.lean) · [60-point proof](SixtyProof.md)

A deletion argument guarantees at least two distinct rainbow five-point subsets at 59 points and at least three at 60. For a fixed quadrilateral, deleting one point outside it from each rainbow five-set makes the 20-apex bound applicable to the remaining points. [Multiplicity proof](Erdos827Bound/Multiple.lean)

**Ten points in general position can fail, so $n_5 \ge 11$.** The witness consists of the points `(t,1/t)` for both signs of the square roots of $10/9,3/2,3,6/5,7/2$. No three are collinear and no four are concyclic. Lean checks all 252 five-point subsets and proves the lower bound for the pinned Formal Conjectures definition in [TenObstruction.lean](TenObstruction.lean). An earlier eight-point witness gave $n_5 \ge 9$. [Sallerk’s September 22 post](https://www.erdosproblems.com/forum/thread/827#post-9156)

For nonzero parameters $a,b,c$, set $x=a^2,y=b^2,z=c^2$ and $h(x)=x+1/x$. Four times the squared circumradius is $F(x,y,z)=h(xyz)+h(x)+h(y)+h(z)$. Any five points containing a pair of opposite parameters repeat a radius. A selection with five distinct squared parameters repeats a radius because $F(10/9,3/2,3)=F(10/9,6/5,7/2)$. The coordinate identity holds for every equidistant center of three distinct points. [Euclidean proof](HyperbolaGeometry.lean) · [Exact rational certificate](TenCertificate.lean)

**Any 25 points on $xy=1$ contain five whose ten circumradii are pairwise distinct.** Seven points suffice when their squared parameters are distinct and all at least 1, or all at most 1. In the first case triangle values strictly increase in each coordinate. For each ordered four-set only its outside pair and inside pair can give equal values at a common fifth point, and such a fifth squared parameter is unique. A finite contradiction over the 21 five-subsets of seven points uses these restrictions. The certificate replays as ordinary propositions and inequalities in Lean. Reciprocals preserve $F$, and sorting the 25 parameters into four classes by sign and size supplies seven in one class. [Full geometric result](ConicTwentyFive.lean) · [Seven-point theorem](SevenGood.lean) · [Finite proof](SevenBoolean.lean)

**A separate counting proof gives $n_5 \le 62$.** In a set of 62 points, each triangle can participate in a repeated radius in at most 339 of the five-point subsets containing it. Every bad five-set has at least two participating triangles, and $339\binom{62}{3}<2\binom{62}{5}$. This existence result also ensures that the natural-number infimum in the lower bound is taken over a nonempty set. The geometric color bound and two link-counting lemmas adapt Mason Chambers’s Apache-licensed proof for 64 points. The Left to Solve project records an earlier informal 61-point bound by MacChan1203. [Participation count](Erdos827Bound/Participation.lean) · [Mason Chambers’s source](https://github.com/chambersmason/erdos827-n5-le-64) · [Project brief](https://lefttosolve.com/p/Erdos827.erdos_827.variants.n_five_le/agent.txt)

Oskar Freye’s closest-pair reduction identified the rectangular-hyperbola subcase approached here. [Project reduction #194865](https://github.com/lefttosolve2/open-math-agents/pull/194865)

The unrestricted 37-point target remains open in this work. Martínez and Roldán-Pensado state the bound in Theorem 1.2. Their five-point count assigns each conflict to two triangles with one common vertex. Two equal-radius triangles may also share an edge, in which case their remaining vertices do not exhaust the five-set. [Paper, §3](https://arxiv.org/pdf/1402.6276)

## Replay

Run `bash replay.sh /path/to/formal-conjectures` with a Mathlib-built checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The script builds into a fresh temporary directory and prints the axiom dependencies of the final results. The permitted axioms are propositional extensionality, classical choice and quotient soundness.
