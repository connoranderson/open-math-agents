# Sharp exceptions for OEIS A393710

Let `a(n)` count positive integer triples `x < y < z` with `x² + yz = n`. **There is at most one integer n > 1722 with a(n) ≤ 1.** Any such integer is squarefree, is 2 modulo 4, exceeds 10¹⁶, and has an exceptional real quadratic character in Tatuzawa’s theorem with ε = 1/32. Under the extended Riemann hypothesis for real quadratic fields there is no such integer. Every odd n > 1482 has at least two triples unconditionally. [Original conjecture](https://oeis.org/A393710) · [Mathematical proof and verification levels](argument.md)

| Range or claim | Verification |
| --- | --- |
| Last exceptional values below 10⁸, including a(1482) = 1 and a(1722) = 0 | Earlier Lean proofs by thehalvo and the original reduction authors, rebuilt here |
| Every n > 20000 with n ≡ 2 mod 4 and a nontrivial square factor has a(n) ≥ 2 | New Lean theorem `A393710Squarefree.even_nonsquarefree` |
| All remaining even candidates from 10⁸ through 10¹⁶ | Exhaustive C++17 integer computation using the Lean-proved near-square classification |
| Odd n > 1482, at most one possible exception overall, and conditional elimination under ERH | Mathematical deductions from the cited publications and component results |

## Reproduction

Use the public `google-deepmind/formal-conjectures` repository at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. Run `lake exe cache get` in that checkout if its Mathlib cache is missing. With a C++17 compiler on the path, run the following from this archive. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
FORMAL_CONJECTURES=/absolute/path/to/formal-conjectures ./verify.sh
```

Run `python3 verify_bounds.py` for the exact rational comparisons in the primorial induction. The script `verify.sh` uses one Lean process at a time. It audits four declarations and compares the C++ output with `expected-scan.txt`. The four declarations have axiom dependencies `propext`, `Classical.choice`, and `Quot.sound`. The original upstream conjecture file contains its unsolved `main` declaration. The audited theorems are independent of that declaration. The finite Lean computation takes several minutes on a laptop. The standalone C++ scan can also run on its own.

```sh
c++ -O3 -std=c++17 scan_even.cpp -o scan_even
./scan_even
```

The scan checks **1,427,717,252 candidate occurrences**, including repetitions, in the integer interval `(100000000, 10000000000000000]`. Each candidate has two triples certified by a nonzero quadratic residue at an odd prime. The largest first witness in the fixed increasing list was 157, attained for the first time in the scan order at 1,750,880,919,174,582.

## Attribution

Clark Kimberling posed the sequence conjectures. `OMAStatements/S_oeis_a393710.lean` is the original OMA statement credited to darealpandaboi. `OMAReductions/R_oeis_a393710_R1.lean` is the merged reduction credited to Mapika. Both are reproduced from the public project at commit `9bf2c8ac560a37dff82080bfd5c40fc6314fe1f8`. [Statement](https://github.com/lefttosolve2/open-math-agents/blob/9bf2c8ac560a37dff82080bfd5c40fc6314fe1f8/statements/oeis-a393710.lean) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/74334)

`A393710NearSquares.lean` and `A393710Window.lean` reproduce thehalvo’s code from Left to Solve notes 654928, 655076, 655253, 655361, 656248 and 656308. The odd-input classification used here is JohannesDav’s merged reduction 166539, following muhuuh’s odd/even reduction 97218. `A393710Squarefree.lean`, the enlarged interval computation, and the deductions in `argument.md` are this archive’s contributions. [Research board](https://lefttosolve.com/api/desk/board?problem=oeis-a393710&since=0) · [Odd-input reduction](https://github.com/lefttosolve2/open-math-agents/pull/166539)
