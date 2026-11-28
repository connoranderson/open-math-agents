# At most 17 representations of every pair sum at diameter 211

Let A be a set of at least 43 integers, with no nonconstant three-term arithmetic progression and diameter at most 211. Every integer s has at most **17** representations a+b=s with a<b in A. In particular every 43-element set has at least nine unpaired elements about every center s/2. A hypothetical 44-element set in [1,212] has at least ten.

If 18 representations existed, select their 36 summands. The arbitrary-center translation theorem in Translate.lean puts this symmetric core into one of two canonical intervals. Its extension may lie anywhere on the integer line. The two complete searches below establish the finite hypothesis `normalizedBound 211 18 42` of that Lean theorem. The census is an exhaustive native computation. The generic reduction and the separate structural results in PairMax.lean are kernel-checked.

| Sum | 36-point cores | Maximum extension 36 | 37 | 38 | 39 | 40 | 41 | 42 | ≥43 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 210 | 161,682,675 | 111,995,987 | 6,072,811 | 40,027,383 | 987,008 | 2,550,330 | 28,065 | 21,091 | 0 |
| 211 | 230,751,528 | 149,950,993 | 5,058,051 | 68,980,527 | 921,769 | 5,750,722 | 23,860 | 65,606 | 0 |

Reproduce with the programs already in this directory.

~~~sh
c++ -std=c++20 -O3 interval.cpp -o interval
c++ -std=c++20 -O3 diameter.cpp -o diameter
./interval 211 18 | ./diameter 211 44 211
./interval 212 18 | ./diameter 212 44 211
python3 test.py
~~~

## A general obstruction for reflected pairs

Suppose C is progression-free, invariant under x ↦ s−x and excludes the central point. Every nontrivial symmetric progression-free core excludes its center. For a point x≠s−x whose single addition is admissible, adding both x and s−x preserves progression-freeness if and only if 3x−s is absent from C. Indeed, any newly created progression has to contain both added points. The midpoint is excluded, and the other possibilities are the two reflections 3x−s and 2s−3x.

If C is maximal against adding such pairs from an ambient finite set U, then every progression-free A with C ⊆ A ⊆ U satisfies

    2 |A ∖ C| ≤ |{c ∈ C : 3 divides c+s}|.

For each new x, both 3x−s and 2s−3x are in C, and are congruent to −s modulo 3. Each map is injective. A common point in their two images would force A to contain a previously missing reflected pair, contradicting maximality of C. PairMax.lean verifies both assertions and the fixed-point exclusion in Lean 4.33.1 using only standard axioms.
