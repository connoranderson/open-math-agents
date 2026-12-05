# Seven points suffice with collinear triples allowed

Consider a finite set in the real plane with at most three points on each line and at most three on each circle. Give each collinear triple circumradius infinity. The smallest number of points that guarantees four whose four triples have pairwise distinct circumradii is **seven**. The same threshold holds under the original condition that no three points are collinear. [Threshold theorems](FourComplete.lean) · [Definitions and six-point lower bound](Erdos827Bound/FourWeakThreshold.lean)

The original seven-point theorem for sets with no three collinear points was reported by sallerk on September 22, 2026. Kiichi reported an independent formal proof two days later. Both reports give the interval from seven to nine when collinear triples are allowed. Martínez and Roldán-Pensado introduced the infinite-radius convention and proved the upper bound nine in Theorem 1.2. [Sallerk’s report](https://www.erdosproblems.com/forum/thread/827#post-9156) · [Kiichi’s account](https://computoergosum.com/en/principia/erdos-827-n4.html) · [Martínez and Roldán-Pensado](https://arxiv.org/pdf/1402.6276)

## Directions of chords

Identify the plane with the complex numbers. For distinct points define the unoriented direction $e_{ab}=(a-b)/\overline{a-b}$. Reversing a chord preserves its direction. The directions form a multiplicative abelian group. The finite proof writes this group additively.

Suppose two triangles $abc,abd$ have the same finite circumradius. Their circumcenters are distinct, since four concyclic points are excluded. Reflection across the chord exchanges those centers. The complex direction identity on each circle gives $e_{ac}e_{ad}=e_{bc}e_{bd}$. At most one triple of a quartet can be collinear under the four-on-a-line exclusion. Hence a repeated radius in a quartet always gives one of these finite identities, with six possible choices of the common chord. [Paired chord identity](ChordDirections.lean) · [Finite witnesses](Erdos827Bound/FourWeakGeometry.lean)

There is a second constraint. If $e_{ac}e_{bd}=e_{bc}e_{ad}$, the four points are concyclic or collinear. In the noncollinear case the identity forces the two circumcenters to coincide. In the collinear case it forces the fourth point onto the same line. Both alternatives violate the hypotheses. This argument permits a collinear triple. [Circle-or-line proof](ChordWeak.lean) · [Group formulation](FourModel.lean)

## A finite contradiction

For seven labelled points there are 35 quartets. Assume each quartet has a repeated circumradius. Choose any of its six common chords, giving 210 possible witness statements across the configuration. In additive notation each witness is a homogeneous integer equation among the 21 edge directions. An integer combination of some witnesses that equals a forbidden opposite-edge relation proves those witnesses cannot all hold simultaneously. The certificate uses 175 such geometric obstructions up to relabelling. [Integer relations](FourSeeds.lean)

A deduction records a set of witness assumptions. It can use a previously proved obstruction under a permutation of the seven labels. It can also choose a quartet and derive a contradiction for each of its six possible common chords. Starting with the geometric obstructions, 18,272 such deductions establish the empty assumption set. Every implication in the certificate can be checked without a solver. Run `python3 verify_four.py` beside the compressed certificate to verify the integer combinations, permutations, six-way splits and final contradiction. [Independent verifier](verify_four.py) · [Certificate](four-directions.json.gz) · [Lean contradiction](FourClosed.lean)

For sharpness take the six points $(t,1/t)$ with $t$ in $\{-4,-3,-2,2,3,4\}$. They are in the original general position. The triangle labels from their squared parameters show that each quartet repeats a finite radius. [Six-point configuration](Erdos827Bound/FourObstruction.lean)
