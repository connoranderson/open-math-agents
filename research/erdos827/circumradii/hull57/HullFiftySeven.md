# Rainbow five-sets in a 57-point set with at least 15 extreme points

Any set of 57 planar sites, with no three collinear and no four concyclic, contains at least 1,797 five-sets with distinct triangle circumradii if its convex hull has at least 15 vertices. Interior sites are allowed. The affine lower bound below gives 8,079 for 16 hull vertices after evaluation by the verifier.

## How much a small radius class costs

Let R count rainbow fives, G five-sets containing a poor quartet, D poor quartets, and J equal-radius triangle pairs whose five-site union contains no poor quartet. A poor quartet has two triangles of the same radius. Then Y=4,187,106 ≤ R+G+J. Let t=29,260. For a triangle T let d count sites extending it to a poor quartet, so Σd=4D. Write A(d)=choose(d,2)+15−5d. The signed 59-point archive's quantitative shadow estimate and nine-site cut give

    20G+8Σ A(d)+δ ≤ 20(45D+6t),         108 #{T : d=6} ≤ 29δ.

The proof uses MacChan1203's quartet shadow and a finite expansion inequality for the Johnson graph of triples on nine sites. Keep the degree-by-degree correction p(d)=116A(d)−54(d−5−[d=6]). Multiplying the first inequality by 29/2 and using the second gives

    290G+216D+Σ p(d) ≤ 290·45D+2010t.

For each T and a∈T, let u count possible partners at a contributing to J. Each partner uses two of the 54−d eligible sites. The radius and the chord from a to a given site fix at most two possible circle centers. No four sites are concyclic, so the graph on eligible sites has degree at most two, and u≤54−d. Also u≤m−1, where m=m(a,r) counts *all* triangles with that apex and radius. This second estimate retains small classes lost in the original 58-point proof. Define

    c(m) = min_{0≤d≤54} [p(d)+435 max(55−m−d,0)].

Both p and c are nonnegative. Summing c(m)≤p(d)+435(54−d−u) over all apex–triangle incidences counts p(d) three times and each pair in J twice. Eliminating G and J yields

    870Y + Σ_{a,r} m c(m) ≤ 870R + 3(11094D+25500t).                 (1)

The radius classes at the hull vertices alone may be retained on the left. [Signed 58-point count](https://github.com/connoranderson/open-math-agents/blob/ff9dcf1a30f7450fa20b4ab174813f4fc48730a5/research/erdos827/circumradii/fiftyeight/FiftyEightCount.md)

## Short chords on the hull

Let h be the outer hull size. For 1≤k<h/2, write e_k for the number of pairs supported by the h unoriented hull chords joining cyclic labels i and i+k. Among 55 eligible observers, the chord matching has at most 27 pairs. There is also an angular bound

    e_k ≤ (112−h)k−1.                                                  (2)

For a directed chord, an observer sees the counterclockwise increment between its endpoint lines modulo π, measured in (0,π). Two eligible observers of equal circumradius on this chord have increments summing to π. This follows from the sine rule, with the equal increment alternative excluded by nonconcyclicity. Over the hull observers, the total of these increments is (h−2)kπ. The oriented lines wind once modulo π around the hull at each hull vertex, counting that vertex's missing chord-end angles by subtracting the exterior turns along the step-k star. For an interior observer the polar rays to the hull sweep through 2π. The sum of step-k positive polar increments is 2kπ and passing to projective increments can only decrease it. The full eligible mass is therefore at most (112−h)kπ. At least one observer goes unmatched on every chord since 55 is odd, giving strict inequality before integer rounding. The detailed hull-end angle calculation is in the signed convex proof. [Hull angular identity](https://github.com/connoranderson/open-math-agents/blob/a1df32b13db2003daa0694866457059978307a8a/research/erdos827/circumradii/convex37/Proof.md)

Summing the deficits on spans 1 through 4 against the uniform 27-pair cap on all 1,596 chords gives D≤44,208−118h. For each hull vertex, mark its k predecessors and k successors on the hull. A radius class at that vertex occupies at most 2min(m,k) marked vertices. A given short chord is incident to exactly 55 minus its number of matched pairs distinct radii. Counting both ends and applying (2) shows that the marked sums U_k=Σ min(m,k), taken over all hull apex classes, satisfy

    U_1 ≥ 56h−111,    U_2 ≥ 113h−334,    U_3 ≥ 171h−669.

Each hull apex has choose(56,2)=1,540 triangles. On each class, for every 0≤m≤56, the following finite integer certificate holds.

    4350 min(m,1)+4350 min(m,2)+97794 min(m,3) ≤ 5m c(m)+6344m.

Summing and inserting the resulting cost in (1) gives R≥1,302,674/725 at h=15. The bound increases linearly for h≥15. Integrality yields R≥1,797.

## Two consecutive convex layers

The argument also treats a convex layer of h points with q sites exterior to its polygon and the other sites interior. For a fixed exterior observer, the real signed turns over individual edges sum to zero. Passing to positive angles modulo π adds π exactly on the visible edges. There is at least one and at most h−1 visible edge. The sum on the k-windows is at most k times the sum on edges, since reducing the sum of successive positive representatives modulo π can only decrease it. Interior observers still contribute at most 2kπ. For odd n=57, the unused observer makes this bound strict. Alternatively, delete all q external sites. The hull bound without integer strictness then applies on 57−q sites, and restoring the external sites adds at most q pairs per chord. These give

    e_k ≤ min(27h, k(112−h+q(h−3))−1, hq+k(112−2q−h)).

For k=1, the complementary angles give a further bound. The total forward angle is at least (h−2 + 2(57−h−q) + q)π from hull, interior and exterior observers respectively. Subtract from 55hπ and use the positive unmatched reverse angles. For k>1 we only need the upper bounds above. For each class, among the 2k marked neighboring sites, at least 2(m+k−56) are of degree two. Counting the matched pairs at both endpoints gives Σ max(m+k−56,0) ≤ Σ_{j≤k} e_j. This and the previous U_k lower bounds give two finite collections of bounds for each layer.

The chords of two distinct onion layers are disjoint. Their apex classes are also disjoint. Thus both contributions to the D cut and both contributions to the class cost in (1) add. The following table gives a sufficient minimum size of the second hull after deleting the first. Every larger second layer is checked separately.

| Outer hull | Sufficient second hull | Guaranteed rainbow fives |
|---:|---:|---:|
| 3 | 16 | 1869 |
| 4 | 17 | 3465 |
| 5 | 17 | 2115 |
| 6 | 17 | 1069 |
| 7 | 17 | 23 |
| 8 | 18 | 3816 |
| 9 | 18 | 3735 |
| 10 | 17 | 546 |
| 11 | 17 | 1799 |
| 12 | 16 | 1460 |
| 13 | 14 | 284 |
| 14 | 11 | 363 |

For each layer size pair `layers_dual.json` supplies nonnegative multipliers for the lower or upper truncated sums. The verifier chooses the greatest lower-bound coefficient on class mass compatible with all 56 possible positive class sizes, by a rational minimum. Summing over classes proves the bound with no rounding beyond the final ceiling.

## Verification

Run `python3 verify_hull.py` followed by `python3 verify_layers.py` with the standard library. The companion `HullCharge.lean` verifies the shadow substitution, apical estimate, every class certificate, the sum over finite families, and the final integer bound. Its last theorem takes the stated geometric incidence and counting inequalities as hypotheses. The argument above connects those hypotheses to the original plane configuration. Shell and radius-class estimates extend the signed convex and unrestricted 58-point proofs by the Left to Solve counting and geometry desks.
