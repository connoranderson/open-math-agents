# Certifying finite upper bounds for progression-free sets

`CertifiedUpper.lean` proves that an unsatisfiable counting formula gives an upper bound for `Set.IsAPOfLengthFree.maxCard` in the pinned formal-conjectures library. It also handles reflection orbits and a prescribed central point. Its general soundness theorems use only propext, Classical.choice and Quot.sound.

The variables represent membership and prefix counts. If a set contains at least the proposed number of points, its actual indicator and prefix counts satisfy every counting clause. Each progression clause requires at least one term to be absent. The formal proof constructs the corresponding arithmetic progression with the upstream cardinality convention. For symmetric sets, the shortened counter counts the paired orbits in the left half. A separate theorem bounds the entire set by twice that count plus the central contribution.

`Certify.lean` emits DIMACS directly from those definitions. Its check mode rebuilds the formula in memory and runs the standard Lean LRAT checker on an externally supplied proof. The five finite computations below returned true. These runs evaluate a checker whose soundness theorem Lean has proved. The general checked-upper theorem exposes that Boolean check as an explicit hypothesis.

| Mode | Interval | AP length | Excluded threshold | Initial clauses | LRAT steps checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| plain | 54 | 7 | 43 points | 4,904 | 35,867 |
| plain | 66 | 7 | 52 points | 7,247 | 112,732 |
| center-in | 117 | 5 | 31 pairs plus the center | 5,282 | 183,378 |
| center-out | 117 | 5 | 35 pairs | 5,750 | 526,546 |
| pairs | 148 | 6 | 48 pairs | 9,270 | 3,120,351 |

For the seven-term problem these computations give upper bounds 42 at length 54 and 51 at length 66. Deleting one endpoint gives 43 as an upper bound at 55. Explicit matching sets for all three values were independently checked in Lean. [Witnesses and seven-term research record](https://github.com/connoranderson/open-math-agents/tree/c0a4263f8012537db643ac603c495376a8139e71/research/erdos-142/seven)

For the symmetry-restricted problems, the corresponding maximum sizes are 61, 68 and 94 respectively. [Witnesses and a separate encoding](../reflection/README.md)

## Reproduction

Use the pinned formal-conjectures checkout with Lean 4.33.1 and the CaDiCaL distributed with that toolchain. Put this directory on LEAN_PATH alongside the paths from `lake env`. Run the following inside this directory in that environment.

```sh
lean -o CertifiedUpper.olean CertifiedUpper.lean
lean --run Certify.lean emit plain 54 7 43 problem.cnf
cadical -q --lrat problem.cnf problem.lrat
lean --run Certify.lean check plain 54 7 43 problem.lrat
```

CaDiCaL returns exit code 20 for an unsatisfiable formula. Its result is used only after the LRAT check succeeds. For the other rows, substitute the mode, interval length, progression length and numerical threshold from the table. A grouped mode interprets the threshold as a number of reflected pairs. No previously published finite upper bound enters any of these five formulas.
