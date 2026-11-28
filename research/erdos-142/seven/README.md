# Exact finite values for seven-term progression-free sets

Write r₇(N) for the largest size of a subset of [1,N] containing no seven distinct terms in arithmetic progression. Erdős problem 142 asks for the asymptotics of this extremal function.

## Exact values beginning at 150

An exhaustive computation gives **r₇(150)=111** using the earlier published finite upper bounds. Every one of 116,300 obstruction cores was rechecked against a second SAT encoding, and an independent complete enumeration checked coverage. Thirty further values follow from this upper bound, interval subadditivity and matching witnesses. They include r₇(151)=112, r₇(152)=113 and r₇(153)=114. The lower bounds and the deductions from the explicit upper inputs passed the Lean kernel. The full data, including the computational upper argument and both replay procedures, are available in the [frontier archive](frontier150/README.md).

The cyclic maximum in ℤ/(p²) for p-term progressions is **(p−1)² for every prime p**. The complete Lean proof uses the planar blocking-set theorem. [Proof and construction](cyclic/README.md)

## Three entries in Rubin's table

| N | Rubin, printed Table I | Recomputed maximum |
|---:|---:|---:|
| 54 | 43 | 42 |
| 55 | 44 | 43 |
| 66 | 52 | 51 |

Shao, Deng, Liang and Xu had already corrected these values. Their Table 4 gives 42 at 54, 45 at 57 and 51 at 65–66. Since the maximum can rise by at most one per step, their entries at 54 and 57 force 43 at 55. We independently reconstructed the corrections. The covering certificate in the kernel subdirectory gives closed Lean theorems for 54 and 55. For 66, two independent SAT encodings supply checked upper certificates and Lean verifies a matching witness. [Rubin, 1973, Table I](https://oeis.org/A003002/a003002.pdf) · [Shao et al., 2012](https://doi.org/10.1016/j.jcss.2011.09.003) · [Original Table 4, public extraction](https://figures.semanticscholar.org/a568323e8a8289248744af71ac5887dff58679b9/6-Table4-1.png)

## Extending the 2012 table

Shao et al.’s table ends at r₇(148)=110. A search seeded by their 148-point construction found a 111-element set in [1,149]. Its seven-term progression test is a closed Lean calculation. Deleting 149 proves the matching upper bound from their final entry, giving **r₇(149)=111**. With bit positions numbered from 1, the new witness mask is 1414864976797335505506280155746874897605588974. [Original Table 4](https://figures.semanticscholar.org/a568323e8a8289248744af71ac5887dff58679b9/6-Table4-1.png)

The same published data, interval subadditivity and matching base-seven digit witnesses determine forty further individual entries. The overlapping endpoints in the display agree. We have checked these indices against Table 4. Publication priority beyond that comparison is unconfirmed.

| N | r₇(N) |
|---|---|
| 174 | 132 |
| 178–181 | N−43 |
| 182–188 | N−44 |
| 188–190 | 144 |
| 216 | 162 |
| 220–223 | N−55 |
| 224–230 | N−56 |
| 231–237 | N−57 |
| 237–239 | 180 |
| 286–290 | 216 |

In particular, the base-seven set already has 216 elements at N=286, while r₇(290) ≤ 2r₇(145) = 216. This bounds every intervening maximum. The other intervals follow by the same monotonicity, or by a gain of exactly one per step between two attained bounds. Beyond.lean records nine earlier upper inputs explicitly, at N = 45, 62, 66, 70, 94, 108, 112, 119 and 145. The 45-point entry appears in Rubin, and the other eight appear in Shao et al. The additional 149-point theorem takes the separate upper input at 148.

## Additional subadditive checks

The values below through 140 were already determined by Shao et al. The 188 entry extends beyond their table. Our enumeration reproduces every finite upper input below. `Seven.lean` proves the matching lower bounds without external assumptions. Its `exactN` theorems take the displayed smaller upper bounds as explicit hypotheses. Translation preserves progression-freeness, so splitting the ambient interval gives r₇(a+b) ≤ r₇(a)+r₇(b).

| N | r₇(N) | Upper inputs |
|---:|---:|---|
| 132 | 102 | r₇(62) ≤ 48 and r₇(70) ≤ 54 |
| 136 | 105 | r₇(66) ≤ 51 and r₇(70) ≤ 54 |
| 137 | 106 | r₇(66) ≤ 51 and r₇(71) ≤ 55 |
| 138 | 107 | r₇(66) ≤ 51 and r₇(72) ≤ 56 |
| 139 | 108 | r₇(45) ≤ 36 and r₇(94) ≤ 72 |
| 140 | 108 | r₇(70) ≤ 54, used twice |
| 188 | 144 | r₇(94) ≤ 72, used twice |

For every row take the numbers x with 1 ≤ x ≤ N for which x−1 has no digit 6 in base seven. If seven terms with positive step d were present, the first base-seven digit at which d is nonzero would run through all residues, including 6. These finite instances are also verified by intersecting the witness mask with its shifts. The prime digit construction was used by Wagstaff. [Wagstaff, 1972](https://doi.org/10.1090/S0025-5718-1972-0325500-5)

## Sharp extremum after removing one residue

For arbitrary interval length, put N=7q+t with 0≤t<7. The sharp maximum among all seven-term progression-free subsets of [1,N] missing at least one residue modulo seven is

**t r₇(q+1) + (6−t) r₇(q).**

Exactly t residue classes have length q+1. Omitting a shorter class leaves t long fibers and 6−t short ones. Since a progression with step coprime to seven would meet the omitted class, one may choose an extremizer independently in each surviving fiber. The same fiber count bounds any other choice of omitted class. Both directions are proved for every q and t by `missing_residue_upper` and `missing_residue_attain` in `Fibers.lean`.

At N=149 the bound is 110, and at N=150 it is 111. Thus every 111-element extremizer at 149 meets all seven residues. The same lemma forces any prospective 112-element set at 150 to meet every residue. The Lean proof of this constraint uses the three disjoint seven-point intervals in [1,21] and needs no published bound. The later exhaustive search documented above rules out 112.

Among sets in [1,7N−1] omitting every multiple of seven, the exact largest size is 6r₇(N). A progression with step indivisible by seven meets the missing residue. A progression with step divisible by seven lies in one fiber and descends to a seven-term progression in its quotient. Hence the six fibers may independently use any extremizers for [1,N]. The file checks both directions for arbitrary punctured sets (`punctured_iff`), the matching cardinal bound (`punctured_upper`), and the construction (`lift_spec`, `amplify`).

A verified 38-element set in [1,49] consequently yields r₇(49·7ᵐ) ≥ 38·6ᵐ at every m ≥ 0. On these intervals the base-seven digit construction alone has size 36·6ᵐ.

## Reproduction

Compile `enumerate.cpp` with `c++ -O3 -std=c++17 enumerate.cpp -o enumerate`. Run `./enumerate` to reproduce `enumeration.txt`. Each line contains N, the maximum, the number of recursive calls, and one witnessing set.

The enumeration starts at the empty interval. At stage N the previous maximum may increase by at most one, since deleting N loses at most one element. The search branches on each successive point. Adding a point is impossible if it completes a seven-term progression or if any chosen suffix exceeds the previously computed maximum for an interval of its length. Omitting a point is impossible if the remaining interval cannot provide the required cardinality. The procedure considers all remaining possibilities and reads no precomputed bound.

`plain_sat.py N t` writes a separate DIMACS encoding. A true point variable denotes membership. Each seven-term progression contributes a clause forbidding simultaneous membership. Forward prefix-counter implications count holes, with an upper limit of N−t. Any satisfying subset extends to the exact prefix counters, and any satisfying assignment has at most N−t holes.

```
python3 plain_sat.py 54 43 > check54.cnf
cadical -q --lrat check54.cnf check54.lrat
python3 plain_sat.py 66 52 > check66.cnf
cadical -q --lrat check66.cnf check66.lrat
```

Both SAT instances returned UNSAT. The Lean standard library’s executable LRAT checker returned `true` for both proofs, with 30,164 and 102,034 proof steps respectively. A separate encoding generated in Lean and proved sound for `Set.IsAPOfLengthFree.maxCard` returned UNSAT with independently checked proofs of 35,867 and 112,732 steps. The standard-axiom kernel check of `Seven.lean` is recorded in `lean-check.txt`. The file uses Mathlib and `FormalConjecturesForMathlib.Combinatorics.AP.Basic` from the pinned OMA formal-conjectures environment.
