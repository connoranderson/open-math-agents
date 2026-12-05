# Counting rainbow fives on a rectangular hyperbola

A rainbow five is a set of five points with ten distinct circumradii. A similarity preserves this property. On the normalized hyperbola a point with signed parameter t has coordinates (t, 1/t). The circumradius of a triangle with three distinct squared parameters depends only on those squares. Each good five-element set of squared parameters therefore lifts to 2^j rainbow point sets if j of its squares have two representatives.

## Geometric inputs

SevenMixResult proves that seven distinct positive squares with no four-product equal to one contain a rainbow five. GPEightTransfer proves the corresponding assertion for any eight signed square labels realized in general position. A quartet of distinct squares of product one cannot contain a label with both signs present. Choosing that sign could otherwise make the signed product positive, so it would equal one, making the four points concyclic. The four singletons in a unit quartet must consequently include one or three negative parameters.

## Deletion

Mark all labels that are doubled in the original point set. A subconfiguration has d labels with both signs present, a marked labels left with one sign, p original positive singletons and n original negative singletons. It has m=d+a+p+n labels and N=m+d signed points. Any seven labels whose original singleton signs occur p'=0 times on the positive side, n'=0 times on the negative side, or at most twice on each side, contain no unit quartet. All eight-label subsets qualify without a sign restriction.

Let R be the number of selected signed rainbow fives, with distinct square labels. A lower bound L(d,a,p,n) on R satisfies two deletion estimates. Write

    S = aL(d,a−1,p,n) + pL(d,a,p−1,n) + nL(d,a,p,n−1).

The two inequalities are

    (m−5)R ≥ S + dL(d−1,a,p,n),
    (N−5)R ≥ S + 2dL(d−1,a+1,p,n).

In the first sum every rainbow five survives m−5 label deletions. In the second each survives N−5 point deletions. An eligible seven- or eight-label pool has at least 2^max(0,5−a−p−n) signed rainbow fives.

For the 13-point estimate it suffices to strengthen one eight-label case, up to interchanging signs. Three labels are doubled, two are positive singletons and three are negative singletons. Deleting any negative singleton leaves an eligible seven. If a rainbow five omits k of these negative singletons, its five labels use at least k doubled labels, giving weight at least 2^k ≥ 2k. Covering all three deletions costs at least six signed fives. This is the only extra base case in mixed_states.py.

## Replaying the proof

SevenMixedScore, SevenMixedPool, SevenMixedRecurrence, SevenMixedTriple and SevenMixedFour verify the recurrence and base cases. SevenMixedSigns, SevenMixedQuartets, SevenMixedCover and SevenMixedLift verify the geometric inputs and inject the independent choices of signs into distinct point fives. SevenMixedSingle proves the 15-point supplemental base: on eight labels with one original singleton and seven doubles, at least three good pentads exist and at least one omits the singleton, giving at least 64 signed fives. The compiled geometric proof uses the raw restricted sets in the Euclidean formulation.

The Python scripts write ordinary Lean theorem applications. Each nontrivial table entry supplies its predecessor theorems and a strict numerical inequality that Lean checks with decide. An omitted term has lower bound zero. For the 13-point bound, the 473 required states lie in SevenMixedTable13M7 through SevenMixedTable13M13. SevenMixedInitial13 verifies all initial sign-class counts. SevenMixed13 and SevenMixedQuadratic combine this result with SevenMixResult and transport it by similarity.

The larger certificate has 25-, 27- and 34-point stages. Each stage imports earlier states and adds the new ones it needs. mixed_large_order.txt gives their dependency order. Intermediate initial totals 26 and 33 use states already present at grades 26 and 33. The final public declarations use the GPMagnitude.QuadraticAt convention for an arbitrary nonsingular rectangular hyperbola. The planar transfer SevenMixedPlanar combines the 26-point and 33-point estimates with the earlier Johnson-shadow, wedge and aggregate fan estimates.

## Verified bounds

| Number of points | Hyperbola | Unrestricted plane |
| ---: | ---: | ---: |
| 13 | 16 | |
| 15 | 49 | |
| 25 | 1,143 | |
| 26 | 1,432 | |
| 27 | 1,779 | |
| 33 | 5,489 | |
| 34 | 6,469 | |
| 59 | | 1,432 |
| 60 | | 5,489 |

The geometric theorems are unconditional. The final planar declarations are SharpHyperbola.Mixed.at59 and SharpHyperbola.Mixed.at60. The kernel axiom audits include only propext, Classical.choice and Quot.sound.
