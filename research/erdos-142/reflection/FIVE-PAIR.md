# When two admissible reflected points create a five-term progression

Let C be a finite symmetric set of integers, with center 0 and 0 outside C. Suppose adding r>0 alone preserves five-term-progression-freeness. By symmetry, adding −r alone does too. Adding **both** creates a five-term progression if and only if at least one of the following holds.

1. Both 3r and 5r belong to C.
2. There is a positive integer u with r=3u such that u and 5u belong to C.

If the original reflection center is a half-integer, use doubled coordinates x ↦ 2x−s, where s is the sum of a reflected pair. This bijection onto its parity class preserves integer arithmetic progressions in both directions on that class.

For the forward implication the new progression must contain both −r and r. If their positions differ by two or four, the progression contains 0. Adjacent positions force the absolute radii 3r and 5r to occur among its other terms. Positions three apart force r=3u and the absolute radii u and 5u. Conversely, the five integers −3u, −u, u, 3u, 5u give the required progression in both cases, taking u=r in the first.

**A counting consequence.** Let E be a finite set of missing positive radii r that are singly admissible and jointly obstructed in this way. There is an injection from E to the positive multiples of five in C. Assign the first type to 5r and the second type to 5u. A shared image 5u would require both candidate radii u and 3u to be missing, whereas each obstruction requires the other candidate to be in C. In addition, each assigned point b satisfies 5r≤3b. Thus every such r is at most three fifths of the core radius. The set {−5,−1,1,5} and r=3 attain equality.

The Lean kernel verifies the equivalence, the cardinality and distance inequalities, the reflection lemma, and sharpness. The axiom reports use propext, Classical.choice and Quot.sound. These results apply for arbitrary sizes and require no search or previously published extremal values.

```sh
lean -o CenterGeometry.olean CenterGeometry.lean
LEAN_PATH=".:${LEAN_PATH}" lean FivePair.lean
```
