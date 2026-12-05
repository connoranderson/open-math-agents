# The contribution of rich pentagons in convex position

For a strictly convex general-position set of n sites let F be the family of four-point subsets containing two triangles of the same circumradius. Let D = |F|, t = binom(n,3), and K_i be the number of five-point subsets containing i members of F. By the five-site lemma K₅ = 0. Call a five-set rich if it contains four members, and intermediate if it contains two or three. Put M = K₂ + K₃.

**Six-site exclusion.** No six-set has five or six rich facets. If four of its five-site facets are rich, its two other facets are both intermediate. This statement concerns the selection of any one certifying shared chord for each member of F, even if some members have several possible chords.

A six-set has 15 quartets. Enumerate their 32,768 membership masks. Each mask gives the number kᵢ of poor quartets in the five-set omitting site i. A mask containing kᵢ = 5 has already been ruled out. The remaining masks that would violate the exclusion number 201. In a rich five-set, select its poor quartet witnesses and mark the missing quartet by a wildcard. Of all assignments with at most one wildcard, the exact angle argument of the five-site proof leaves 190 labels with one wildcard. More labels could be removed using other geometric constraints. These 190 suffice. Consistent choices on the overlapping rich facets of the 201 masks leave 7,138 distinct partial assignments on six sites. For each there is an exact integer contradiction using the same ordered-direction inequalities and nonconcyclicity as in the five-site proof. Unknown chord choices on the other quartets are unnecessary. The local witness classification and all 7,138 contradictions are checked in the replay below.

**Charging inequality.** For Q in F let r(Q) count rich pentagons containing Q. Let Z be any six-set, let d be its number of poor quartets, and let p count pairs of distinct rich five-facets whose common quartet is poor. The finite degree inequality is

    8p ≤ 3 Σ_{intermediate facets Y of Z} (d − k(Y)).

It can also be checked by a six-vertex graph. Make i,j adjacent when their complementary four-set is poor. The six degrees are kᵢ, d is the edge count, and p is the number of edges joining two vertices of degree four. The replay verifies the displayed integer inequality for every remaining mask.

Summing the left side over Z gives 8 Σ_Q binom(r(Q),2). On the right, for an intermediate five-set Y, the sum over Z containing it of d(Z)−k(Y) counts choices of a triple T in Y and an external x with T+x poor. The global degree d(T) is at most six by the two chord caps in the five-site note. Each poor quartet inside Y has four triples. Consequently the right side is at most 3(52K₂+48K₃) ≤ 156M.

Each rich five-set contains four poor quartets, so Σ r(Q)=4K₄. The inequality binom(r,2) ≥ r−1 now gives 32K₄ ≤ 8D+156M.

Finally Σ_T binom(d(T),2) = Σ_i binom(i,2)Kᵢ, by counting two poor quartets sharing a triple. Also Σ d(T)=4D and binom(d,2) ≥ 3d−6. Hence

    12D−6t ≤ K₂+3K₃+6K₄ ≤ (3/2)D+(129/4)M.

In particular **42D ≤ 24t+129M**. The calculation keeps a separate half-unit saving per intermediate facet in the four-set shadow. Indeed the shadow size is (n−4)D − (1/2)Σ_T binom(d(T),2) − M/2.

## Replay

Run these commands using Python 3.10 or later in this directory.

    python3 convex_proof.py
    python3 convex_six_verify.py

The two replays use only the Python standard library. Every five- and six-site integer certificate is checked coefficient by coefficient. The five-site theorem also has a Lean version in the real-angle model. The six-site finite classification and the geometric lifting and counting arguments are verified at the respective levels described above.

The original classification found the certificates through linear programming; optional generators are supplied for reproducibility and use NumPy and SciPy. The optional generators are separate from the proof replay.
