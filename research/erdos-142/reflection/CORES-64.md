# Every reflection center leaves at least seven unmatched points

Let A be a set of at least 69 integers, of diameter at most 116, with no five-term arithmetic progression. Every integer s has at most 31 representations as an unordered sum of two distinct elements of A. In particular, at least seven elements of a 69-element set have no distinct reflected partner about any given center s/2. The case in which the center belongs to A retains the earlier bound of 30 pairs. The endpoint-deletion lemma also gives at most 31 pairs for any noncentral sum in a set of 70 elements in an interval of 118 sites, and at most 32 for the central sum.

## Reduction to 64-point cores

If s had 32 representations, select 32 complete reflected pairs to obtain a symmetric 64-point set C without its midpoint. Translate C into [1,N] with center (N+1)/2. Here N=116 for a half-integer center and N=117 for an integer center. Normalize the minimum element of C to its actual index j in this interval. As there must be 32 representative indices on the left, 1 ≤ j ≤ 27 in both cases. Additional points may lie outside [1,N]. If C permits another reflected pair inside [1,N] while retaining progression-freeness, the 64-point set occurs among the pair deletions of the complete 66-point census. All such deletions, 2,594 and 753,462 distinct cores respectively, were previously checked and none extends to 69 points of diameter 116. [66-point census](CORES-66.md)

Now suppose C permits no further reflected pair in its normalized interval. Choose five further points from A and reflect the whole configuration if necessary so that at least three of the five lie in the left closed half-line. All lie in [N+1−j−116,j+116]. The formula tests every five-term progression and forbids pairs at distance above 116. Interior extras must avoid the opposite of any other extra. For an integer center the midpoint is also excluded because including it would give a symmetric 65-point set containing its center, exceeding the separately certified maximum of 61. [Center-inclusive certificate](README.md)

For an interior extra at doubled radius r, adding it singly to C is admissible, while adding the pair of opposite signs is forbidden by maximality. Thus either 3r and 5r are in the doubled radii of C, or r=3u and u and 5u are present. Distinct missing interior radii inject into occupied radii 5u for which exactly one of u and 3u is occupied. The exterior points all lie on the same side because points on opposite exterior sides would have distance at least N+1>116. At most max(0,1−min(domain)) extras can be exterior, giving the required lower bound on distinct eligible radii. [Five-term pair obstruction and injection](FIVE-PAIR.md)

## Certificate coverage

There are 27 first-orbit cases for each center. For N=116 and j=1, split into all 16 assignments of orbit bits 2,9,18,27. All 69 resulting formulas were unsatisfiable. Lean's standard LRAT checker accepted 25,161,882 proof actions for N=116 and 9,092,217 for N=117. The audit rebuilt every initial formula, confirmed its SHA-256 digest, and verified that the reported cases exhaust the partition. The translation of the geometric restrictions into CNF is documented above. This is a computer-assisted bound on reflection multiplicities. The unrestricted value at interval length 117 remains undetermined by it.

## Replay

In a directory containing these scripts, set CADICAL to the pinned CaDiCaL executable and LEAN to the pinned Lean executable. The first two commands generate the base orbit encodings. Solver timeouts affect the time to reproduce a case.

```sh
python3 orbits.py 5 116 64 300
python3 orbits.py 5 117 64 300
python3 check_maximal_cases.py 116 300
python3 check_maximal_cases.py 117 300
python3 plain_cubes.py extras-5-116-64-69-116-maximal-first1.cnf last64 2,9,18,27 300
python3 audit64.py
```

The JSON lines retain the initial CNF hashes, proof hashes, pinned checker reports and split assumptions. Proofs are regenerated for replay and checked before their temporary files are reclaimed.
