# A 256-case cover for 45 points in [1,213]

Any 45-element 3-term-progression-free subset of [1,213], after possible
reflection, extends one of 256 assignments to [1,10], [104,110], and [204,213].
Five of the assignments have 12 selected points. Exhaustive extension searches
exclude all five, leaving 251 cases.

The inputs r₃(203) ≤ 41, r₃(208) ≤ 42 and r₃(211) ≤ 43 imply that both
outermost points at each end are selected, as are at least three of the first
five and four of the first ten positions at either end. Only 12 ten-bit masks
satisfy these requirements and avoid internal progressions. The two endpoints
forbid 107. More generally, each pair formed from the two end blocks forbids
its central midpoint when integral. These dependencies are explicit in the
Lean theorem. [Cariboni’s table](https://oeis.org/A003002/b003002.txt)

Lean verifies coverage of every actual set satisfying these hypotheses, and
computes 490 oriented assignments, 22 reflection-fixed assignments, and 256
canonical assignments. The direct Python generator independently enumerates all
the intermediate masks. The resulting positive-point distribution is:

| Selected points | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Canonical cases | 28 | 86 | 103 | 34 | 5 |

The following five individual exclusion results come from native exhaustive
search. The supplied runner refines each case through the 16 rightmost and 12
leftmost positions before applying a disjoint clique-cover search to all
remaining feasible positions. Its boundary-count pruning follows from the
same three input table entries by monotonicity.

| Canonical ID | Subcases | Search nodes |
| ---: | ---: | ---: |
| 145 | 198 | 77,871,655 |
| 179 | 227 | 181,695,227 |
| 209 | 244 | 278,016,828 |
| 249 | 184 | 315,729,137 |
| 255 | 299 | 386,204,713 |

## Reproduce

~~~sh
python3 generate.py > cubes.jsonl
c++ -O3 -std=c++20 checker.cpp -o checker
python3 replay.py
~~~

The generated JSONL has SHA-256
3edb685c04b284b99a773afa25ff3e7450cae6f9f4d2ed643b5c79f663b6066f.
To replay one case, pass its ID to the runner. The C++20 compiler must support
unsigned 128-bit integers. Cover.lean checks using Mathlib under Lean 4.33.1.
The 251 remaining extension cases still need to be resolved before this approach
gives r₃(213) ≤ 44.
