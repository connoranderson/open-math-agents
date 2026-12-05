# How many quartets have four distinct radii?

A rainbow quartet has four different triangle circumradii. A collinear triple receives radius infinity. Assume that every line and every circle contains at most three of the points.

## Two quartets among seven planar points

Every seven points contain at least **two** rainbow quartets. Assume all quartets except possibly one have an equal-radius witness. The paired-chord and opposite-edge relations in the seven-point threshold proof apply to every witness. The following independent exhaustive certificate uses exact integer arithmetic. Run `python3 verify_two.py` beside its data file. The threshold theorem itself also has a Lean proof. [Chord relations](FourDirections.md) · [Python checker](verify_two.py) · [Certificate](two-quartets.json.gz) · [Lean threshold](FourComplete.lean)

Number the points from zero through six so that point six belongs to the exceptional quartet. On the other six points every quartet has a witness. On their first five points the 7,776 choices split into 79 permutation classes. The verifier checks this coverage directly. A search tree then examines the remaining quartets of the six points, always checking all six choices at a branch. Every discarded leaf presents an integer combination of the witness equations giving a forbidden opposite-edge relation. The 1,868 remaining leaves lie in 224 classes under permutation of six points. Together those classes give 130,464 labelled patterns.

If the exceptional quartet is $\{i,j,k,6\}$, deleting any one of its four vertices leaves a fully covered six-point set. These four sets together contain all 34 required quartets. Normalize the set omitting point six to one of the 224 representatives, and choose three of its vertices for $i,j,k$. The verifier joins the other three six-point patterns on their common five-point subsets. The resulting 3,028 candidates each contain a checked integer obstruction. This rules out a single exceptional quartet.

## Three quartets among seven planar points

In fact there are at least **three**. Suppose all but two distinct quartets have witnesses. Two four-element subsets of a seven-element set must intersect. Label a point of their intersection six. The six-point set omitting it is fully covered, so the preceding 224 classes suffice as starting configurations. [Independent verifier](verify_three.py) · [Additional certificate](three-quartets.json.gz)

For each other vertex in the union of the two exceptional quartets, deleting that vertex leaves at most one exceptional quartet. The checker enumerates such six-point assignments with a fixed, fully covered five-point overlap, branching over all choices on the other required quartets. Across the 79 normalized five-point patterns and ten possible exceptions on a six-face, it records 65,674 complete partial assignments. Each discarded branch contains a checked integer obstruction. The normalized root together with these faces covers every required quartet: one containing point six omits a vertex in the union of the two exceptions, whose union has at least five points.

For each of the 224 roots the checker joins compatible patterns for every pair of exceptional quartets containing point six. Exactly 670 candidates remain. The original relations exclude 621. Seven further integer relations and their relabelings exclude the rest. Run `python3 verify_three.py` alongside `verify_two.py` and both data files to replay both counts.

For $n\ge7$ this gives at least $\lceil 3\binom n4/35\rceil$ rainbow quartets. Count pairs consisting of a seven-point set and a rainbow quartet in it. A rainbow quartet occurs in exactly $\binom{n-4}3$ such pairs.

## Exact count on a rectangular hyperbola

For $n=2m+r$ with $r\in\{0,1\}$, the least possible number of rainbow quartets among $n$ points in general position on a nondegenerate rectangular hyperbola is
\[
16\binom m4+8r\binom m3.
\]
In particular the minimum among seven points on such a hyperbola is eight. The Lean theorem gives the exact minimum for every nonsingular translated and rotated rectangular hyperbola. [Sharp plane theorem](QuartetSimilarities.lean) · [Normalized extremizers](QuartetExtremizers.lean)

A similarity puts the hyperbola in the form $(t,1/t)$. Label each point by $t^2$. Each label has one or two representatives. The shared-chord radius identity shows that a quartet is rainbow exactly when its four labels are distinct and their product differs from one. A quartet of distinct labels with product one must consist entirely of singleton labels. Otherwise a choice of signs makes the product of the four signed parameters one, giving a concyclic quartet. Each three singleton labels can occur in at most one excluded quartet because their product fixes the fourth. [Radius identity](HyperbolaGeometry.lean) · [Sign restriction](SevenMixedSigns.lean)

Give each label its multiplicity as a weight. The count of rainbow quartets is the sum of products of weights over four distinct labels, less the number of excluded quartets of singleton labels. Pair two singleton labels $x,y$ and replace them in this count by one label of weight two. Keep the excluded quartets that avoid both labels. In the sum of weights, quartets using exactly one of $x,y$ retain their combined contribution. The amount lost is the sum of products of weights over pairs of the remaining labels.

Let $s$ be the original number of singletons. Let $A$ count excluded quartets containing both $x,y$, and $B$ count those containing exactly one. Count a choice of $x$ or $y$ in such a quartet together with a pair of other singleton labels distinct from both. Each quartet counted by $A$ contributes two choices, and each counted by $B$ contributes three. Each chosen triple extends to at most one excluded quartet. Thus $2A+3B\le2\binom{s-2}{2}$. Removing the $A+B$ exclusions restores at most $\binom{s-2}{2}$, which is at most the weight lost. Pairing singletons therefore never increases the count. Continuing until at most one singleton remains proves the formula as a lower bound.

To attain it, take any $m$ distinct positive parameters greater than one together with their negatives, and one additional, distinct positive parameter greater than one if $r=1$. The optional parameter is chosen distinct in magnitude from every other pair. This is in general position and has no unit product of four labels. Choosing four distinct labels now gives exactly the displayed count. [General-position proof](HyperbolaPosition.lean)


For $n\ge5$ equality requires exactly $m+r$ distinct squares, so all but at most one signed parameter occur in opposite pairs. The next attainable number of rainbow quartets on the normalized curve exceeds the minimum by $4\binom{m-1}{2}+2r(m-1)$. In particular a general-position seven-point set on this curve has either eight rainbow quartets or at least sixteen, and both counts occur. [Rigidity and second minimum](QuartetRigidity.lean)
