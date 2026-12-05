# Every 59 points in general position determine a rainbow five

Suppose a set of 59 points has no three collinear and no four concyclic, and that every five-set contains two triangles of the same circumradius. Use the notation of the [60-point proof](SixtyProof.md). Write t = 32,509 for the number of triangles, E for the number of edge-sharing equal-radius pairs, D for the number of poor four-sets, and H = E − D. A poor four-set contains an equal-radius pair. The same wedge argument with the 25-point rectangular-hyperbola result gives at least 4E − 3t − (212/5)H singleton-sharing pairs whose five-set already contains a poor four-set.

A chord leaves 57 possible completing vertices. Each color occurs at most twice, so E ≤ C(59,2)·28 = 47,908. At each apex, m ranges over its link edge counts by color. Each m ≤ 58, and their sum is C(58,2) = 1,653. By transferring one unit from a smaller nonempty entry to a larger entry below 58, the sum of C(m,2) can only increase. The maximizer consists of 28 entries of 58 and one of 29. Thus L = Σ C(m,2) ≤ 2,754,710 across all apices.

## The shadow correction

Let d(T) be the number of poor four-sets above a triple T and k(Y) the number of poor four-sets inside a five-set Y. Define

    A = Σ_T (d(T)−5)(d(T)−6)/2,
    δ = Σ_Y k(Y)(k(Y)−1)(5−k(Y)),
    N₆ = #{T : d(T)=6}.

All three are nonnegative. The exact excess in C(d,2)≥5d−15 is the summand of A. If k≥1, the excess in k−(2/5)C(k,2)≥1 equals (k−1)(5−k)/5. It is at least k(k−1)(5−k)/20 since k≤4 in every case with positive excess. The case k=0 contributes zero. MacChan1203's shadow double count therefore gives, for the number G of five-sets containing a poor four-set,

    G + (2/5)A + δ/20 ≤ 47D + 6t.

The elementary pointwise inequality 1_{d=6}≥d−5−(d−5)(d−6) gives N₆≥4D−5t−2A.

## Quantitative expansion on nine points

For each T put B(T)=T∪{x : T∪{x} is a poor four-set, x∉T}. Two triples are adjacent if their union is a poor four-set. For each oriented adjacency T→U and each x∈B(T) outside B(U), the five-set (T∪U)∪{x} has a distinguished poor four-set T∪U, a second poor four-set T∪{x}, and a nonpoor four-set U∪{x}. Conversely these three choices in a five-set reconstruct T,U,x. Indeed the two triples are the intersections of the distinguished four-set with the other two. Thus

    δ = Σ_{T→U} |B(T) outside B(U)|.

Group the degree-six triples by their nine-point value B(T). For a fixed B let C be its group. Every extension inside B of a triple in C is poor. Among the 126 four-subsets of B at most C(9,2)·3 = 108 are poor, because each of B's 36 chords has seven possible third vertices and can witness at most three equal pairs. Hence at least 18 four-sets of B have all their faces in the complement F of C among B's 84 triples.

Consider the Johnson graph on those 84 triples, joining two when they share two points. The following exact finite lemma applies.

> If at least 18 four-sets have all four faces in F, at least (108/29)·|C| Johnson edges join C to F.

Every edge in this cut is also a global adjacency, since its C endpoint has its entire set B as its extension block. For a fixed unordered global edge, two cuts count it only when both endpoints have degree six with different labels. Their blocks then have symmetric difference at least two. If only one endpoint is counted, the two blocks differ, so their symmetric difference is at least one. Summing all local cuts proves 29δ ≥ 108N₆. Substitution yields the strengthened shadow bound

    G + (27/145)(4D−5t) ≤ 47D + 6t,

where the discarded coefficient of A is 2/5−54/145 = 4/145 ≥ 0.

## Verification of the finite lemma

Label B by 0,...,8. Shift a triple family F along a consecutive pair i,i+1 by moving a triple containing i+1 and missing i to the triple with i in its place, whenever that destination is absent. This preserves cardinality. For each orbit of four-sets under swapping i and i+1, the number of completed tetrahedra cannot decrease. If only one of the two swapped four-sets was complete, the lower one's four faces are now all present. If both were complete they stay complete. For a four-set containing both or neither index, its faces involving a swapped index are either fixed or paired, so prior completeness persists.

The number of internal adjacent pairs of triples cannot decrease either. A pair whose endpoints favor opposite directions of the shift must be the two swapped copies of the same triple, because the endpoints already share two vertices. Its indicator is unchanged. Every remaining orbit of adjacent pairs either is fixed, has one fixed endpoint, or sorts both endpoints toward the same side. In the last case pairing the two larger indicators and the two smaller ones can only increase their sum of products. The graph has constant degree 18, so its cut cannot increase under the shift. The sum of vertex labels over all triples decreases at each nontrivial shift, giving termination. A stable family is closed under componentwise decrease of an increasing triple of labels.

For a stable family F, an included triple i<j<k has i+j+k−3 smaller adjacent triples, all present. It is the greatest face of exactly i completed four-sets, obtained by adjoining one of the i smaller labels. The internal unordered edge and tetrahedron counts are therefore additive. Writing a=|F| and e for the internal unordered edge count, the desired inequality is

    108(84−a) + 58e ≤ 522a.

The independent enumerator [shadow59.py](shadow59.py) visits all 21,760 stable triple families. It counts actual adjacent pairs and all four-faces-present tests directly. The minimum cut divided by |C| over nonempty C is 108/29, attained by a 26-member F with 126 internal unordered edges.

The smaller proof certificate uses the additive weights u(i,j,k)=630−58(i+j+k−3). The target becomes Σ_{F}u≥9,072. At each node, L⊆F⊆H records forced entries and available entries. A leaf closes whenever Σ_H i<18, or when the sum of positive weights on L plus the sum of negative weights on H is ≥9,072. At an internal node, choosing a triple forces all of its componentwise predecessors, while excluding it excludes its successors. The certificate has 43 binary decisions and 44 leaves. Its [generator](make_johnson_compact.py) uses exact integers.

## Final count

The total number of poor five-sets is at most G + L−2E minus the singleton-sharing pairs already covered by G. Substituting the shadow and wedge bounds gives

    41E + L + 9t − (23/5)H − (27/145)(4D−5t).

Since D = E−H, the coefficient of H is negative and the coefficient of E is positive. Substituting E=47,908, L=2,754,710 and t=32,509 yields 5,006,102.8. There are C(59,5) = 5,006,386 five-sets, contradicting the assumption that every one is poor. The count gives a gap of 283.2 inside this contradiction.

[Final Lean theorem](FiftyNineFull.lean) · [Finite certificate](JohnsonCertificate.lean) · [Shifting proof](JohnsonCompression.lean) · [Global count](Erdos827Bound/Count59.lean) · [Replay instructions](README.md#replay)
