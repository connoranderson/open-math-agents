# Exact finite values for seven-term progression-free sets

Write r₇(N) for the largest size of a subset of [1,N] containing no seven distinct terms in arithmetic progression. Erdős problem 142 asks for the asymptotics of this extremal function.

## Three entries in Rubin's table

| N | Rubin, printed Table I | Recomputed maximum |
|---:|---:|---:|
| 54 | 43 | 42 |
| 55 | 44 | 43 |
| 66 | 52 | 51 |

The integer enumeration includes a witness at every N through 94. An independent SAT calculation excludes 43 elements at 54 and 52 at 66. Removing the last point gives r₇(55) ≤ r₇(54)+1. `Seven.lean` checks the matching witnesses directly. The comparison uses the printed entries on the fifth PDF page. Shao, Deng, Liang and Xu later published further exact values. Their abstract confirms work on these sequences, but we could not inspect their seven-term table. Priority for these corrections and for the larger evaluations below is unconfirmed. [Rubin, 1973, Table I](https://oeis.org/A003002/a003002.pdf) · [Shao et al., 2012](https://doi.org/10.1016/j.jcss.2011.09.003)

## Larger exact values

The enumeration reproduces every finite upper input below. `Seven.lean` proves the matching lower bounds without external assumptions. Its `exactN` theorems take the displayed smaller upper bounds as explicit hypotheses. Translation preserves progression-freeness, so splitting the ambient interval gives r₇(a+b) ≤ r₇(a)+r₇(b).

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
