# Two extremal five-term-free sets and a bound at every reflection center

Let A be any finite set of integers of diameter at most 116 that contains at least 69 points and no five-term arithmetic progression. Every integer s has at most **33 representations** as s = x+y with x,y in A and x<y. In particular, for every reflection center, at least three points of a 69-point set lack a distinct partner. If s/2 itself belongs to A, at most 30 distinct pairs have sum s and at least eight members of a 69-point set are unpaired after its center is set aside.

The proof classifies the 68-point symmetric sets. In [1,117] **exactly two** five-term-free sets of size 68 omit the midpoint and are invariant under x ↦ 118−x. Their full membership masks, with bit x denoting x, are

```text
310867238560465139254178105736543726
310867239024692653986195707213102574
```

Both contain 1 and 117. The first replaces the pair {29,89} in the second by {31,87}, so they share 66 points. Every possible extra integer that preserves diameter completes a five-term progression. `FiveRigid.lean` proves both maximality statements directly in the kernel. Its lookup entries provide a starting point and positive common difference for each possible addition.

To see why this handles every center, select 34 distinct pairs with sum s. Their 68 points form a symmetric core without a midpoint. If s is odd, translate the core into [1,116] with pair sum 117. This is impossible by the independently checked 34-pair upper exclusion there. If s is even, translate the core into [1,117] with sum 118. It is then one of the two classified sets. Its endpoints force *the entire ambient set* into those same 117 positions, where maximality precludes the 69th point. When s/2 belongs to A, the core of all paired points together with the center fits in the centered [1,117]. The previously certified upper bound of 61 for that subclass gives at most 30 pairs.

`CenterGeometry.lean` proves the translation and the reduction from three normalized bounds to arbitrary pair sums. Its hypotheses explicitly record the finite cases. Passing results for the finite computations are below. These LRAT checks used no previously published finite values.

| Finite check | CNF clauses | Checked LRAT steps |
| --- | ---: | ---: |
| [1,117], 68-point symmetric cores, excluding the two listed | 4,174 | 2,441,105 |
| [1,116], 34 paired orbits | 5,603 | 1,166,856 |
| [1,115], 34 paired orbits with midpoint absent | 5,508 | 751,086 |
| [1,110], 33 paired orbits | 5,122 | 315,637 |
| [1,111], 33 paired orbits with midpoint absent | 5,150 | 440,610 |

The length-115 check handles the narrower integer-centered case directly. The restricted maxima are exactly 66 at length 116 and exactly 66 without the midpoint at length 115. Matching full masks (bit x for point x) are `158222350696601278859445922036434846` and `38363552750337558549518895647283420` respectively.

The shortest even-length centered interval supporting 33 reflected pairs is **112**. A matching full mask is `10028863575288723103543541675178462`. The shortest odd-length centered interval supporting 33 reflected pairs is **113**. The length-115 witness spans just positions 2 through 114. Translation gives a witness in [1,113]. The length-110 and length-111 exclusions rule out all smaller lengths in the respective parities by centered embedding. Run `orbits.py` at each of the positive sizes with target 66 to generate checked examples.

For sets of at least 70 points in [1,118], deleting a suitable endpoint preserves each pair sum except possibly the central sum 119, which loses at most one representation. Consequently all other sums have at most 33 representations and 119 has at most 34. `EndpointPairs.lean` proves this implication for every translated interval. The exact unrestricted maxima at lengths 117 and 118 remain undetermined by these results.

## Reproduce

Use the project's pinned Lean 4.33.1 environment. In the reflection directory run the following commands. CaDiCaL returns 20 for each unsatisfiable instance. The script checks the two positive masks independently when constructing their blocking clauses.

```sh
python3 orbits.py 5 117 68 300
python3 classify68.py
cadical -q --lrat enum-5-117-68.cnf blocked.lrat
lean --run VerifyLRAT.lean enum-5-117-68.cnf blocked.lrat
lean -o CenterGeometry.olean CenterGeometry.lean
LEAN_PATH=".:${LEAN_PATH}" lean FiveRigid.lean
```

To repeat the other LRAT checks, use Certify.lean in the adjacent certified-upper directory as described in its README. The arguments for the four rows are `pairs 116 5 34`, `center-out 115 5 34`, `pairs 110 5 33` and `center-out 111 5 33`. To repeat the center-inclusive upper bound, use `center-in 117 5 31`.
