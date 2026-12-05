# Every sixty points in general position determine a rainbow five

Let X be a sixty-point set in the Euclidean plane with no three collinear and no four concyclic. Color each triangle by its circumradius. Call a set poor if it contains two triangles of the same color. Suppose every five-set is poor. We use the separately established theorem that 25 points on a nondegenerate rectangular hyperbola contain a rainbow five. The five-set count below strengthens MacChan1203's 61-point argument, native note 1334452, by removing a second source of multiple counting.

Write t = C(60,3) = 34,220. Let E count all pairs of triangles of the same color with a common edge. Let D count poor four-sets and H = E − D. A fixed edge and radius admit at most two completing vertices. Indeed there are at most two circle centers, and no circle contains four points. Thus each triangle has at most three same-color neighbors sharing an edge, giving 2E ≤ 3t.

For an apex a and color r, put an edge between b,c in X minus a when abc has color r. This link graph has maximum degree two, hence at most 59 edges. Write m for the edge count, and sum L = Σ C(m,2) over all apices and colors. Each triangle contributes once at each of its three vertices to Σm. Hence L ≤ 58·3t/2 = 2,977,140. An edge-sharing pair is counted by L at both common vertices. A singleton-sharing pair is counted once. There are L−2E singleton-sharing pairs in all.

## Poor four-sets inside five-sets

Let k(Y) be the number of poor four-subsets of Y and d(T) the number of poor four-sets containing T. Then Σ_Y k(Y)=56D and Σ_T d(T)=4D. Each pair of four-sets inside a five-set has a unique triple intersection, so Σ_Y C(k(Y),2) = Σ_T C(d(T),2). For 0≤k≤5, the indicator that k is positive is at most k−(2/5)C(k,2). For integral d≥0, C(d,2) ≥ 5d−15. Thus the number of five-sets containing a poor four-set is at most 48D+6t.

## Singleton collisions already covered by poor four-sets

At a triangle T with d edge-sharing neighbors of its own color, choose an unordered pair of those neighbors. Call this choice a wedge with center T. Since C(d,2)≥2d−3 and Σd=2E, there are at least 4E−3t wedges. Its two ends meet T in distinct edges by the chord bound. The union of all three triangles has size four or five.

For support of size four all three triangles have the same color. If a color appears h times among the four triangles, it accounts for 3·C(h,3) wedges with this support. If e is the total number of equal-color pairs in this four-set, these wedges cost at most (12/5)(e−1) whenever e≥1. The five possible color multiplicity partitions are 4, 3+1, 2+2, 2+1+1, and 1+1+1+1. Their (e,wedge) counts are respectively (6,12), (3,3), (2,0), (1,0), (0,0). Thus at most (12/5)H wedges have support four.

Each remaining wedge has ends meeting in a single vertex a. They are two disjoint edges bc,de of a fixed link graph at a when the apex is removed. The middle triangle corresponds to a link edge joining an endpoint of bc to one of de. Because its degree bound is two, the joining edges form a matching of size at most two. Each wedge therefore gives one singleton-sharing pair whose five-set already contains a poor four-set. Two wedges with the same ends occur exactly when the two joining edges close a four-cycle. There are exactly two opposite-edge pairs in each four-cycle, so the total number of duplicates is twice the number of cycles counted by apex, color and four outer vertices.

The four outer vertices of such a cycle form a parallelogram. To see this, put its apex at the origin. Write u₁,u₂,u₃,u₄ for the centers in cyclic order of its four equal-radius circumcircles. They have the same length, and the two intersections of circles centered at uᵢ,uᵢ₊₁ are 0 and uᵢ+uᵢ₊₁. Distinct centers follow from the no-four-concyclic condition. The opposite outer vertex sums agree. A nondegenerate parallelogram has at least two distinct equal-radius pairs among its four triangles by the half-turn exchanging opposite vertices. Hence the number of outer parallelograms that occur is at most H.

For a fixed parallelogram Q, its opposite pairs can be written ±u,±v after centering. The rectangular-hyperbola lemma places every admissible cycle apex on the same centered rectangular conic through Q. In the degenerate case the conic is a pair of lines and accommodates no fifth point. In the nonsingular case the 25-point theorem allows at most 24 points on it, of which four are in Q. Thus Q has at most 20 apices. For each apex there is only one possible geometric cyclic order up to reversal and starting point, since nondegenerate parallelograms have a unique opposite pairing. Its color is then determined by any edge. It follows that at most 40H wedges duplicate singleton-sharing pairs.

Write S for the number of singleton-sharing pairs whose union contains a poor four-set. The preceding estimates give

    S ≥ 4E−3t−(212/5)H.

## Final count

Every poor five-set either contains a poor four-set or has a singleton-sharing pair with no poor four-set in its union. The union uniquely determines the latter five-set. Therefore their number is at most

    48D+6t + L−2E − S
    ≤ 42E + L + 9t − (28/5)H
    ≤ 5,440,980.

There are C(60,5) = 5,461,512 five-sets, giving a contradiction with slack 20,532.

## Verification and sources

The final declaration is [ErdosSixty.n_five_le_sixty](SixtyFull.lean). The [aggregate wedge inequality](WedgeAggregate.lean), [geometric apex bound](CycleApexCount.lean), [four-vertex calculation](QuartetLocal.lean), [five-vertex calculation](Erdos827Bound/QuintetLocal.lean), and [final counting inequality](Erdos827Bound/Sixty.lean) give its main steps. See the [replay instructions](README.md#replay).

MacChan1203's note 1334452 on the project introduced the double-intersection bound for the four-set shadow. The two types of intersections of equal-radius triangles address the issue in the proof of Theorem 1.2 by Martínez and Roldán-Pensado. [Project brief](https://lefttosolve.com/p/Erdos827.erdos_827.variants.n_five_le/agent.txt) · [Paper, §3](https://arxiv.org/pdf/1402.6276)
