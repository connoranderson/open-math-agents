# The largest circumradii at an apex of a 57-point set

For 57 planar sites with no three collinear and no four concyclic, a poor quartet is a four-site subset on which two triangles share a circumradius. A rainbow five is a five-site subset on which the ten triangle circumradii are distinct. If there are at most **42,267 poor quartets**, there are at least **17 rainbow fives**. At least **3,790 rainbow fives** exist whenever the convex hull has 15 or more vertices. The table below gives additional sufficient conditions involving the first two convex hulls. These results leave the unrestricted 57-site question open.

## The apical charge

For a triangle T, write d for its number of poor extending sites. Fix an apex A in T and let u be its count of triangle partners at A contributing to the five-site equal-radius-pair count in the 57-site hull argument. Each partner is an edge on the 54−d eligible sites. Let v=54−d and

    p(d) = 116(choose(d,2)+15−5d)−54(d−5−[d=6]).

Writing D for the number of poor quartets and R for rainbow fives, the signed hull argument before class minimization gives

    870 choose(57,5) + Σ [p(d)+435(v−u)] ≤ 870R + 3[11094D+25500 choose(57,3)].

The sum is over all triangle–apex incidences. Each term is nonnegative. We prove that the sum at **each apex** is at least **41,278**. [Signed 57-site hull charge and geometric prerequisites](https://github.com/connoranderson/open-math-agents/tree/3fbcc841794f6961aec219853066f6ce8ca5f64a/research/erdos827/circumradii/hull57)

For a fixed radius r, the 56 sites different from A form a link graph, with BC an edge when ABC has circumradius r. The perpendicular bisectors of the segments AB are lines in general position. Their intersections are exactly the corresponding triangle circumcenters. The graph has maximum degree two because each line meets the circle of radius r around A at most twice.

## Cycles force larger radii

The centers of consecutive edges in a link cycle lie on the same line, so each vertex of the cycle specifies the full chord of that line in the closed disk. An outside line avoids all these centers. If the cycle has odd length s, the two sides of any outside line cannot alternate around all s centers. Thus there is a chord missed by that line. Their intersection lies strictly outside the disk. Distinct outside lines force distinct larger-radius pairs, yielding at least 56−s such pairs.

For an even cycle of length k, mark the pairs of its nonadjacent chords failing to intersect inside the disk. Fix a chord e. If all of its k−3 nonadjacent chords cross e, successive centers along their chain alternate sides of the line of e. Since k−3 is odd, the two neighbors of e extend into opposite open halfplanes, so those neighbors form a marked pair. Consequently every chord either belongs to a marked pair or has two neighbors that form one. A marked pair covers at most four chords in this count, two members and at most two common neighbors. There are at least ⌈k/4⌉ distinct larger-radius pairs within this cycle. Counts for different even cycles are disjoint.

At the largest apex radius no even cycle can occur, and an odd cycle would have to occupy all 56 sites. Its link is consequently a forest of paths, including isolated vertices.

## Charge of a path forest

Let m be the number of edges at the largest radius. A longest path has ℓ vertices. The m−(ℓ−1) edges outside it can occupy only 56−ℓ vertices in paths of size at most ℓ. The verifier examines all feasible integer m and ℓ. For each root edge it upper bounds by s the largest available path size and by b the number of remaining edges after forced deletions. The v eligible sites induce a forest with at least ⌈v/s⌉ components, whence

    v−u ≥ max(⌈v/s⌉, v−b).

For a root outside the chosen path, take s=ℓ and b=m−1. For a root on it, number the vertices 1 through ℓ and write the root as (j,j+1). Sites j−1 and j+2, when present, are poor extenders because their incident triangle at A has the root radius and shares a chord with the root triangle. Delete the endpoints and these poor extenders. The residual pieces on this path have lengths x=max(0,j−2), y=max(0,ℓ−j−2). Take s=max(1,x,y,min(ℓ,56−ℓ)) and b=m−(ℓ−1)+max(0,x−1)+max(0,y−1). For each root minimize p(d)+435(v−u) using the displayed lower bound over all 0≤d≤54, and sum over roots. Minimizing over possible ℓ gives lower bounds of 20,030 for m=1, 39,190 for m=2, and at least 41,278 for every 3≤m≤55.

## The next radii when the top class has one or two edges

Suppose L larger-radius pairs occur at the apex and v>0. Equality u=v requires that the eligible sites comprise entire cycle components. If these include an odd cycle of length s≤v, the odd-cycle argument forces L≥56−s≥d+2. If they contain only even cycles, their internal counts force L≥⌈v/4⌉. Thus L<min(d+2,⌈v/4⌉) implies v−u≥1.

At a radius with m edges, an edge with k neighboring edges loses the root and all k neighbors after deleting its endpoints. Consequently v−u≥max(0,55−m−d+k). Combine this with the previous paragraph and minimize over d to get nondecreasing costs c₀,c₁,c₂. The number of path components, including isolates, is p=56−m. If i of them consist of a single edge, exactly i roots have no neighboring edge. At most e=min(m−i,2(p−i)) further roots have one neighbor. The class costs at least ic₀+ec₁+(m−i−e)c₂. The verifier minimizes this over possible i. For L=1 or L=2 the class costs at least 20,030 for m=1 and at least 21,595 for m≥2.

If the top class has two edges, the next class now suffices. If the top class has one edge and the next class has at least two, the first two contribute at least 41,625. Otherwise all of the first three classes contribute at least 20,030 each. The apex has 1,540 pairs, so the required further radius exists in these small-prefix cases. This proves the uniform lower bound of 41,278.

## Consequences and replay

Summing over all 57 apices in the apical inequality gives R≥2462/145 at D=42,267. On the other hand, the signed single-hull argument already uses the apices of that hull. Adding the present charge on the 57−h other apices gives R≥3,790 for h≥15. For two layers, each layer's cost is at least the larger of its signed angular cost and 41,278 times its size. Other apices give the uniform charge, while the disjoint angular losses on poor quartets still add.

| Outer hull size | Sufficient size of second hull | Guaranteed rainbow fives |
|---:|---:|---:|
| 3 | 16 | 3,672 |
| 4 | 16 | 22 |
| 5 | 17 | 3,776 |
| 6 | 17 | 2,682 |
| 7 | 17 | 1,589 |
| 8 | 17 | 840 |
| 9 | 17 | 1,012 |
| 10 | 17 | 1,969 |
| 11 | 16 | 512 |
| 12 | 15 | 335 |
| 13 | 13 | 298 |
| 14 | 9 | 410 |

Run `python3 replay.py` with standard-library Python 3.10 or later. It verifies the manifest, all forest and early-class bounds, all outer-hull sizes from 15 through 57, and every eligible second-hull size for outer sizes 3 through 14. The files `verify_hull.py`, `verify_layers.py` and `layers_dual.json` are unchanged copies of the signed hull archive's exact certificates. The circle-order and path-forest arguments are proved above; the numerical consequences are replayed with integer and rational arithmetic.
