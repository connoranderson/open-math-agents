# A rainbow five among 58 points

Let X be a set of 58 planar points with no three collinear and no four concyclic. Among its five-point subsets, at least one has ten pairwise distinct triangle circumradii.

Color each triangle by its circumradius. An edge has at most two completions of any given color. The centers of circles of the given radius through its two endpoints lie at the intersection of a line and a circle, and each such circle can contain at most one further point of X.

Call a four-set poor if two of its triangles have the same color. Write D for the number of poor four-sets, t = C(58,3) = 30,856, and G for the number of five-sets containing a poor four-set. Every chord has 56 potential completing sites, and at most two can have any particular color. Hence it supports at most 28 equal-color pairs. Each poor four-set has at least one such witness, so D ≤ 28 C(58,2) = 46,284.

## Singleton collisions outside the shadow

Two triangles in a five-set always share at least one vertex. If they share two vertices, their union is a poor four-set. Count by U the unordered pairs of equal-color triangles sharing exactly one vertex whose five-site union contains no poor four-set. The number of nonrainbow five-sets is at most G + U.

For each triangle T, let B(T) consist of the sites x outside T for which T ∪ {x} is poor, and put d(T) = |B(T)|. Fix a vertex a of T. Every partner of T occurring in U with intersection {a} has the form {a,x,y}, where x and y lie outside T ∪ B(T). Form the graph on those 55 − d(T) sites that joins x to y precisely when {a,x,y} has the color of T. By the two-completion bound each vertex has degree at most two, so the graph has at most 55 − d(T) edges. It bounds the number of partners of T at a.

Each pair in U occurs twice when summing over all marked triangles and their three choices of shared vertex. Each poor four-set is an extension of its four triangles. Thus

    2U ≤ 3 Σ_T (55 − d(T)) = 165t − 12D.

This estimate also holds for arbitrary finite colorings with the two-completion property, with 55 replaced by |X|−3.

## The equality case

MacChan1203's four-set shadow argument gives G ≤ 46D + 6t in this order. Indeed, let k(Y) count the poor four-set facets of Y. One has 1_{k>0} ≤ k − (2/5) C(k,2) for 0 ≤ k ≤ 5. Summing over Y gives Σ k = 54D and Σ C(k,2) = Σ_T C(d(T),2), by intersecting the two distinct facets. The lower bound C(d,2) ≥ 5d−15 and Σ d = 4D yield the claimed estimate.

Consequently

    G + U ≤ 40D + (177/2)t ≤ 4,582,116 = C(58,5).

Equality would force D = 46,284, and every intermediate bound would have to be tight. Equality in the triangle-degree bound requires d(T) ∈ {5,6} for every T. Since 4D = 6t, every d(T) equals six. Equality in the quintet-facet bound requires each k(Y) to be 0, 1 or 5.

Choose any triangle T and let Z = T ∪ B(T), so |Z| = 9. Every four-subset of Z containing T is poor. More generally, suppose a triangle A in Z has Z = A ∪ B(A). If Q is a four-subset of Z containing A, it is poor. For every x ∈ Z outside Q, the five-set Q ∪ {x} has two poor facets Q and A ∪ {x}; hence all five of its facets are poor. For any face A′ of Q, this shows that A′ ∪ {x} is poor for every x ∈ Z outside Q. Its sole extension in Q is poor as well. Thus B(A′) contains all six vertices of Z outside A′, and its size forces equality. By successively exchanging one vertex of a triangle, every triangle of Z is reached from T, since the Johnson graph of triples of a nine-set is connected. Every four-subset of Z would now be poor.

This contradicts the two-completion bound: each chord of Z has seven potential completing sites and supports at most three pairs, giving at most 3 C(9,2) = 108 poor quartets out of C(9,4) = 126. Therefore G + U < C(58,5), which proves the assertion.

UncoveredCharge.lean checks the new estimate for arbitrary finite colorings. The quantitative version of the final step uses the separately checked Johnson graph expansion from the 59-point proof, which yields a positive numerical lower bound for the number of rainbow five-sets. The direct equality argument above avoids that finite expansion for the existence statement.
