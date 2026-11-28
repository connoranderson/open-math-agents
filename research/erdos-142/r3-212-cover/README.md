# A 7,316-case cover for the 212-point Roth problem

Any 44-element, three-progression-free subset of [1,212], after a possible
reflection, must extend one of **7,316 canonical assignments**. Each assignment
pins the 26 positions [1,9], [103,110] and [204,212]. The endpoints are already
forced, leaving 24 additional fixed variables.

The proof uses three published bounds: r₃(203) ≤ 41, r₃(208) ≤ 42 and
r₃(211) ≤ 43. The Lean theorem takes them as explicit hypotheses. It checks the
map from an actual progression-free set to the finite list, the canonical
orientation under reflection, and the counts of oriented and canonical masks.
[Cariboni’s table](https://oeis.org/A003002/b003002.txt)

## Construction

Deleting the last one, four or nine points from the interval shows that a
44-set must contain the final endpoint, at least two of the final four points
and at least three of the final nine. Reflecting gives the same conditions at
the other end. Each end has 41 possible nine-bit masks after excluding
three-term progressions within it.

For a left point 1+i and a right point 212−j, their midpoint is the central
point 103+q exactly when i−j=2q−7. This identity excludes incompatible central
bits. Central progressions are tested as well. There are 14,501 oriented
assignments, of which 131 are fixed by reflection. Choosing a canonical
orientation leaves 7,316.

Ergezer’s published depth-24 global-degree cover has 96,847 oriented survivor
cubes. The search work within individual cubes depends on the variable
selection. A smaller number of cubes alone gives no estimate of total running
time. A complete upper bound at 212 would still require ruling out every
extension of the canonical assignments. [Ergezer’s dataset](https://doi.org/10.5281/zenodo.21413746)

## Reproduce

```sh
python3 generate.py > cubes.jsonl
c++ -O3 -std=c++20 audit.cpp -o audit
./audit
```

The generated JSONL has SHA-256
`ce006c884f49d436db45b63364f7e937f8d610d2aba054b2046cefc413ce8289`.
The independent C++ audit checks all 16,777,216 raw assignments directly.

To inspect a cube using the neighboring finite-search replay, compile its
checker and pass the generated JSONL.

```sh
c++ -O3 -std=c++20 ../r3-212/checker.cpp -o checker
python3 ../r3-212/replay.py 0 --checker ./checker --jsonl cubes.jsonl
```

The formalization uses zero-based physical coordinates, so its central
coordinates 102 through 109 correspond to 103 through 110 here. Lean's axiom
audit reports only standard axioms for both coverage theorems and only
`propext` for the enumerations.
