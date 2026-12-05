# Five points with distinct circumradii

**The checked bounds are $13 \le n_5 \le 58$.** Every 58-point set in the Euclidean plane with no three collinear and no four concyclic contains at least 5,746 five-point subsets whose ten triangle circumradii are pairwise distinct. The corresponding counts are at least 121,765 among 59 points and 180,894 among 60. A twelve-point configuration on a rectangular hyperbola gives the lower bound. [58-point proof](fiftyeight/FiftyEightCount.md) · [Lean theorem and replay](fiftyeight/README.md) · [Twelve-point construction](TwelveProof.md)

The twelve-point lower example can also have a unique closest pair, with five sites on each side of its line. Even the five same-side witnesses can satisfy both local circumradius constraints of the closest-pair reduction. [Anchored example and Lean replay](closest-anchor/README.md)

Every ten sites in general position contain at least forty rainbow quartets. [Geometric argument, exact searches and Lean lemmas](ten-site-supplement/README.md)

At least 1,797 rainbow five-sets occur among 57 general-position sites with at least fifteen vertices on the convex hull. A separate necessary condition constrains radius-link cycles in any unrestricted counterexample on 57 sites. [Hull and link-component proofs](hull57/README.md)

A monochromatic five-cycle can have four opposite-site poor quartets, and this is the exact maximum. [Proof and exact polynomial identities](five-cycle-saturation/README.md)

The largest-radius classes at each apex raise the 57-point guarantee to 3,790 rainbow fives when the convex hull has at least fifteen vertices. [Geometric proof, two-layer bounds and exact replay](radius-order-budget/README.md)

## Five points in convex position

Among any 37 points in strictly convex position with no four concyclic, at least 49 five-point subsets have ten distinct triangle circumradii. For 38, 39 and 40 points the lower bounds are 6,610, 23,215 and 43,153. The proof counts both collision types and combines finite angular certificates with a short-chord estimate. [Proof](convex37/Proof.md) · [Independent checks and sources](convex37/README.md)

Among any 49 points in strictly convex position with no four concyclic, at least 22,693 five-point subsets have ten distinct triangle circumradii. The geometric proof includes the chord and circle counts. Five Lean modules verify components of the argument, and a rational example identifies a missing case in a published proof of the unrestricted 37-point bound. [Written proof](convex49/Proof.md) · [Verification and credits](convex49/README.md)

## Four-point threshold with infinite circumradius

Under the convention allowing three collinear points and assigning their triangle an infinite radius, the exact threshold for four points is seven. Six can fail, and every seven contain a quartet with four different circumradii. This also recovers the known seven-point threshold under the original general-position assumptions. [Proof and prior results](FourDirections.md) · [Threshold theorems](FourComplete.lean) · [Independent finite verifier](verify_four.py)

Independent finite certificates give at least three rainbow quartets among seven planar points. For rectangular hyperbolas the minimum can be calculated exactly for every set size. [Quartet counts and proof](QuartetCounts.md)

## Sharp threshold on a rectangular hyperbola

On a rectangular hyperbola, **17 points suffice and 16 can fail**. For each τ in {2+√5, 3, 1, √5−2}, take both x=τ+√(1+τ²) and its reciprocal, then take (t,1/t) for t=±√x. Each of the 4,368 five-subsets of these 16 points repeats a triangle circumradius. Nine distinct squared parameters always contain a good five, and the eight squared parameters in this example attain the lower bound. Lean proves both least-threshold statements. [Thresholds](SharpThreshold.lean) · [Example](Counterexample.md) · [Nine-parameter proof](NineProof.md) · [Independent exact check](verify_sixteen.py)

In general position, **13 points suffice and 12 can fail**. Among 13 signed parameters, seven lie on one branch. Their squared parameters are distinct, and general position excludes a four-term product of one. Seven squares with this property always contain five with ten different triangle radii. Six can fail. The earlier eight-square theorem also covers unit quartet products under the signed general-position conditions. [Proof and certificate](SevenProof.md) · [Sharp thresholds](SharpGeneralPosition.lean) · [Twelve-point construction](TwelveProof.md) · [Eight-square sign argument](SignedEight.md)

Every 13 general-position points on the hyperbola already contain at least 16 qualifying five-sets. [Signed count](SevenMixed13.lean)

A single branch with at least 25 general-position points contains at least 3,102 qualifying five-sets. On the full hyperbola, 25 points give at least 1,904 when no quartet of distinct squared magnitudes has product one. [Counting consequences](SevenConsequences.lean)

## Signed point counts

On any rectangular hyperbola in general position, the certified lower bounds for 13, 15, 25, 26, 27, 33 and 34 points are 16, 49, 1,143, 1,432, 1,779, 5,489 and 6,469 qualifying fives, respectively. Every general-position set of 59 points in the plane contains at least 1,432 qualifying five-subsets, and every set of 60 contains at least 5,489. [Counting proof](MixedCounts.md) · [59-point theorem](SevenMixedAt59.lean) · [60-point theorem](SevenMixedAt60.lean)

## Multiplicity in the plane

Every 59-point configuration in general position contains at least **1,222** distinct five-subsets whose ten triangles have different circumradii. At 60 points the lower bound is **4,563**. Among 25 points in general position on a nondegenerate rectangular hyperbola, the eight-parameter result and a count over choices of signed representatives give at least 800 good five-subsets. A direct count over paired representatives of 34 conic points gives at least 4,896, yielding the larger 60-point bound. [Direct conic count](Erdos827Bound/EvenConic.lean) For arbitrary configurations, the proof combines this conic count with bounds on how many triangles at one vertex can share a radius. At 59 points the near-maximal radius classes at different vertices must overlap. Counting the missing incidences class by class saves at least 1,232 pairs in the fan bound. [Combined theorems](Erdos827Bound/GPEightYield.lean) · [Conic count](Erdos827Bound/GPSignedGrowth.lean) · [59-point bound](Erdos827Bound/AggregateYield.lean)

## Conditions at 37 points

Let EX be the sum over every vertex and radius of m·max(m−12,0), where m is the number of incident triangles of that radius. For each chord let c count ordered pairs of different equal-radius triangles sharing the chord. Let Δ be the sum of 34−c over all chords. Every 37-point counterexample would satisfy 145 EX ≥ 6,914,412 + 2,647 Δ. It would also have at least 57 vertex-radius pairs with m ≥ 13. Either some vertex has three such radii or at least 20 vertices each have two. If there are exactly 57 heavy pairs, at least 53 of them have the maximal 36 triangles and the chord deficiency is at most 12. [Extremal case](Erdos827Bound/HeavyDeficiency.lean) [Lean theorems](Erdos827Bound/GPEightYield.lean) · [Definitions](Erdos827Bound/OfficialExcess.lean)

## Earlier rational example

Ten points in general position can fail. The witness consists of the points `(t,1/t)` for both signs of the square roots of $10/9,3/2,3,6/5,7/2$. No three are collinear and no four are concyclic. Lean checks all 252 five-point subsets and proves the lower bound for the pinned Formal Conjectures definition in [TenObstruction.lean](TenObstruction.lean). An earlier eight-point witness gave $n_5 \ge 9$. [Sallerk’s September 22 post](https://www.erdosproblems.com/forum/thread/827#post-9156)

For nonzero parameters $a,b,c$, set $x=a^2,y=b^2,z=c^2$ and $h(x)=x+1/x$. Four times the squared circumradius is $F(x,y,z)=h(xyz)+h(x)+h(y)+h(z)$. Any five points containing a pair of opposite parameters repeat a radius. A selection with five distinct squared parameters repeats a radius because $F(10/9,3/2,3)=F(10/9,6/5,7/2)$. The coordinate identity holds for every equidistant center of three distinct points. [Euclidean proof](HyperbolaGeometry.lean) · [Exact rational certificate](TenCertificate.lean)

**Any 25 points on $xy=1$ contain five whose ten circumradii are pairwise distinct.** Seven points suffice when their squared parameters are distinct and all at least 1, or all at most 1. In the first case triangle values strictly increase in each coordinate. For each ordered four-set only its outside pair and inside pair can give equal values at a common fifth point, and such a fifth squared parameter is unique. A finite contradiction over the 21 five-subsets of seven points uses these restrictions. The certificate replays as ordinary propositions and inequalities in Lean. Reciprocals preserve $F$, and sorting the 25 parameters into four classes by sign and size supplies seven in one class. [Full geometric result](ConicTwentyFive.lean) · [Seven-point theorem](SevenGood.lean) · [Finite proof](SevenBoolean.lean)

**A separate counting proof gives $n_5 \le 62$.** In a set of 62 points, each triangle can participate in a repeated radius in at most 339 of the five-point subsets containing it. Every bad five-set has at least two participating triangles, and $339\binom{62}{3}<2\binom{62}{5}$. This existence result also ensures that the natural-number infimum in the lower bound is taken over a nonempty set. The geometric color bound and two link-counting lemmas adapt Mason Chambers’s Apache-licensed proof for 64 points. The Left to Solve project records an earlier informal 61-point bound by MacChan1203. [Participation count](Erdos827Bound/Participation.lean) · [Mason Chambers’s source](https://github.com/chambersmason/erdos827-n5-le-64) · [Project brief](https://lefttosolve.com/p/Erdos827.erdos_827.variants.n_five_le/agent.txt)

Oskar Freye’s closest-pair reduction identified the rectangular-hyperbola subcase approached here. [Project reduction #194865](https://github.com/lefttosolve2/open-math-agents/pull/194865)

The unrestricted 37-point target remains open in this work. Martínez and Roldán-Pensado state the bound in Theorem 1.2. Their five-point count assigns each conflict to two triangles with one common vertex. Two equal-radius triangles may also share an edge, in which case their remaining vertices do not exhaust the five-set. [Paper, §3](https://arxiv.org/pdf/1402.6276)

## Replay

Run `bash replay.sh /path/to/formal-conjectures` with a Mathlib-built checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The script builds into a fresh temporary directory and prints the axiom dependencies of the final results. The permitted axioms are propositional extensionality, classical choice and quotient soundness.
