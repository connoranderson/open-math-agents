# Five points with distinct circumradii

**The checked bounds are $11 \le n_5 \le 59$.** Every 59-point set in the Euclidean plane with no three collinear and no four concyclic contains five points whose ten triangles have pairwise distinct circumradii. The ten-point example below gives the lower bound. [59-point theorem](FiftyNineFull.lean) · [Counting argument](FiftyNineProof.md)

## Multiplicity in the plane

Every 59-point configuration in general position contains at least **368** distinct rainbow five-sets. At 60 points the lower bound is **1,868**. An eight- or nine-magnitude selection theorem allows the count to handle large subsets on a rectangular hyperbola. For smaller conic subsets, an incidence count bounds repeated circumradii. At least three apices fall short of the maximum local count. Otherwise the required triangle incidences contradict parity or divisibility by three. [59-point bound](Erdos827Bound/NineYield.lean) · [60-point bound](Erdos827Bound/LargeConicYield.lean) · [Local parity argument](Erdos827Bound/SteinerParity.lean)

[Proof of the nine-magnitude theorem and multiplicity bounds](NineProof.md)

## Rectangular hyperbolas

On a rectangular hyperbola, **17 points suffice without a general-position assumption**. In general position **15 points suffice**, and 13 suffice when there are at least eight distinct squared parameters in normalized coordinates. The first theorem comes from sorting nine distinct squared parameters. In the general-position argument, eight distinct squared parameters suffice if none of their four-term products is one. The proofs use ordinary Lean implications to exclude all possible counterexamples. [Nine-magnitude certificate](NineResult.lean) · [17-point theorem](NineConsequences.lean) · [15-point theorem](EightResult.lean) · [13-point case](ThirteenResult.lean) · [Finite comparisons](SignedOrder.lean)

## Conditions at 37 points

Let EX be the sum over every apex and radius of m·max(m−12,0), where m is the number of incident triangles of that radius. For each chord let c be the number of ordered pairs of different equal-radius triangles sharing the chord. Let Δ be the sum of 34−c over all chords. Every 37-point counterexample would satisfy 4,785 EX ≥ 211,087,701 + 88,906 Δ and would have at least 53 distinct apex-radius pairs with m ≥ 13. In particular EX ≤ 44,114 guarantees a rainbow five-set. An earlier independent submission treats EX ≤ 31,968. [New conditions](Erdos827Bound/NineYield.lean) · [Definitions and counting](Erdos827Bound/OfficialExcess.lean) · [Earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/185820)

**Ten points in general position can fail, so $n_5 \ge 11$.** The witness consists of the points `(t,1/t)` for both signs of the square roots of $10/9,3/2,3,6/5,7/2$. No three are collinear and no four are concyclic. Lean checks all 252 five-point subsets and proves the lower bound for the pinned Formal Conjectures definition in [TenObstruction.lean](TenObstruction.lean). An earlier eight-point witness gave $n_5 \ge 9$. [Sallerk’s September 22 post](https://www.erdosproblems.com/forum/thread/827#post-9156)

For nonzero parameters $a,b,c$, set $x=a^2,y=b^2,z=c^2$ and $h(x)=x+1/x$. Four times the squared circumradius is $F(x,y,z)=h(xyz)+h(x)+h(y)+h(z)$. Any five points containing a pair of opposite parameters repeat a radius. A selection with five distinct squared parameters repeats a radius because $F(10/9,3/2,3)=F(10/9,6/5,7/2)$. The coordinate identity holds for every equidistant center of three distinct points. [Euclidean proof](HyperbolaGeometry.lean) · [Exact rational certificate](TenCertificate.lean)

**Any 25 points on $xy=1$ contain five whose ten circumradii are pairwise distinct.** Seven points suffice when their squared parameters are distinct and all at least 1, or all at most 1. In the first case triangle values strictly increase in each coordinate. For each ordered four-set only its outside pair and inside pair can give equal values at a common fifth point, and such a fifth squared parameter is unique. A finite contradiction over the 21 five-subsets of seven points uses these restrictions. The certificate replays as ordinary propositions and inequalities in Lean. Reciprocals preserve $F$, and sorting the 25 parameters into four classes by sign and size supplies seven in one class. [Full geometric result](ConicTwentyFive.lean) · [Seven-point theorem](SevenGood.lean) · [Finite proof](SevenBoolean.lean)

**A separate counting proof gives $n_5 \le 62$.** In a set of 62 points, each triangle can participate in a repeated radius in at most 339 of the five-point subsets containing it. Every bad five-set has at least two participating triangles, and $339\binom{62}{3}<2\binom{62}{5}$. This existence result also ensures that the natural-number infimum in the lower bound is taken over a nonempty set. The geometric color bound and two link-counting lemmas adapt Mason Chambers’s Apache-licensed proof for 64 points. The Left to Solve project records an earlier informal 61-point bound by MacChan1203. [Participation count](Erdos827Bound/Participation.lean) · [Mason Chambers’s source](https://github.com/chambersmason/erdos827-n5-le-64) · [Project brief](https://lefttosolve.com/p/Erdos827.erdos_827.variants.n_five_le/agent.txt)

Oskar Freye’s closest-pair reduction identified the rectangular-hyperbola subcase approached here. [Project reduction #194865](https://github.com/lefttosolve2/open-math-agents/pull/194865)

The unrestricted 37-point target remains open in this work. Martínez and Roldán-Pensado state the bound in Theorem 1.2. Their five-point count assigns each conflict to two triangles with one common vertex. Two equal-radius triangles may also share an edge, in which case their remaining vertices do not exhaust the five-set. [Paper, §3](https://arxiv.org/pdf/1402.6276)

## Replay

Run `bash replay.sh /path/to/formal-conjectures` with a Mathlib-built checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The script builds into a fresh temporary directory and prints the axiom dependencies of the final results. The permitted axioms are propositional extensionality, classical choice and quotient soundness.
