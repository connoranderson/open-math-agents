# All 66-point reflected cores and their extensions at diameter 116

Let A be a five-term-progression-free set of integers with at least 69 points and diameter at most 116. **Every integer has at most 32 unordered representations as a sum of two distinct elements of A.** Thus at every reflection center at least five members of a 69-point set lack a distinct reflected partner. If the center belongs to A, the stronger center-inclusive bound of at most 30 pairs still applies.

If some sum had 33 representations, their 66 points would form a symmetric core without a midpoint. Translating the sum to the center of [1,116] or [1,117] according to parity puts all of that core in the corresponding interval. Other points of A may lie outside it. The tables below test all such placements: if the core ranges from l to h, possible extra points range from h−116 to l+116, and the extended set must still have diameter at most 116.

| Center type | 66-point cores | Maximum extension 66 | Maximum extension 67 | Maximum extension 68 | Maximum extension ≥69 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Half-integer, normalized to [1,116] | 80 | 79 | 1 | 0 | 0 |
| Integer, normalized to [1,117] | 26,557 | 26,485 | 5 | 67 | 0 |

The half-integer row gives a sharper result of its own. Any set of at least 68 points and diameter at most 116 has at most 32 distinct-pair representations of every **odd** sum. At length 118, a 70-point set has at most 32 pairs of any noncentral sum and at most 33 pairs of its central sum. Deleting a suitable endpoint proves this from the 69-point bound as in EndpointPairs.lean.

For another partial result at the next smaller core size, consider all 64-point cores that can grow to 66 by adding a reflected pair within their normalized interval. Deleting a reflected pair from every classified 66-point core gives 2,594 distinct such cores of half-integer center and 753,462 of integer center. None has any extension to 69 points of diameter at most 116. This last result concerns only 64-point cores admitting a reflected-pair addition.

## Verification

Each listed mask was checked directly for cardinality and avoidance of all five-term progressions. For completeness, partition the 58 orbit bits into cubes. In each cube insert unit clauses for its pins and one blocking clause for each listed mask that matches the pins. Unsatisfiability excludes all other masks in that cube. The Lean standard-library LRAT checker accepted each such formula. An independent verifier reconstructed and hashed every initial CNF, checked that every pair of cubes was disjoint, and summed their exact volumes to 2⁵⁸.

| Normalized interval | Disjoint cubes | Checked LRAT steps | Total proof bytes |
| --- | ---: | ---: | ---: |
| [1,116] | 49 | 14,964,449 | 1,117,664,176 |
| [1,117] | 218 | 32,356,525 | 2,424,976,905 |

`core_hist.py` checks every individual possible extension, then tests all subsets of the admissible extras against progression-freeness and diameter. `lifted_cores.cpp` implements a separate bit-parallel search and also handles deletion of one reflected pair. Its totals agreed with Python at 66 points. All 108 small regression cases matched direct enumeration, including the optional pair-deletion operation.

## Reproduce

Use the reflection directory, Python 3, a C++17 compiler, Lean 4.33.1, and the version of CaDiCaL distributed with that toolchain. Bit i−1 in a mask specifies the pair {i,N+1−i}. CADICAL and LEAN may be set to executable paths. The replay uses small temporary certificates, checking one cube at a time and retaining its digest and checker result.

```sh
python3 orbits.py 5 116 66 300
python3 orbits.py 5 117 66 300
python3 cover_cores.py orbit-5-116-66.cnf cores-116-66.txt 58 replay116 2 0 49
python3 cover_cores.py orbit-5-117-66.cnf cores-117-66.txt 58 replay117 180 0 218
python3 verify_cube_cover.py orbit-5-116-66.cnf cores-116-66.txt replay116 5 116 66
python3 verify_cube_cover.py orbit-5-117-66.cnf cores-117-66.txt replay117 5 117 66
python3 core_hist.py 116 cores-116-66.txt
python3 core_hist.py 117 cores-117-66.txt
c++ -O3 -std=c++17 lifted_cores.cpp -o lifted_cores
python3 test_lifted.py
./lifted_cores 5 116 116 69 1 cores-116-66.txt
./lifted_cores 5 117 116 69 1 cores-117-66.txt
```

The computations give structural conditions on unrestricted sets. They do not determine the unrestricted maximum at 117 or 118.
