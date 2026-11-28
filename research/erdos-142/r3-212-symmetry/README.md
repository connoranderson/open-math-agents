# Pair sums in dense 3-progression-free sets of diameter at most 211

Let A be a 3-term-progression-free set of integers of diameter at most 211 and
cardinality at least 43. Every integer s has at most **18** representations
as a+b=s with a,b in A and a<b. Thus at least seven members of a 43-set
have no distinct partner for every center s/2. A hypothetical 44-set in
[1,212] has at least eight such members for every center.

The bound follows by exhaustive finite computation. It uses no published
Roth-number table entries. The unrestricted question whether [1,212] contains
a 44-set remains open. [Ergezer's computational frontier](https://doi.org/10.5281/zenodo.21413746)

## Reduction

If s had 19 representations, their 38 points would form a symmetric
progression-free core. Translate every point by t=floor((211−s)/2).
The new sum s+2t is 210 or 211. In each pair the lower summand is now
nonnegative because the pair has difference at most 211. The upper summand
is its reflection. This places the core in [0,210] or [0,211]. The remaining
members of A can fall outside the normalized interval on either side.

Translate.lean verifies the arbitrary-center reduction in the Lean kernel.
Its theorem takes the normalized finite extension bound as an explicit
hypothesis. The C++ enumerator and extension search below establish that
hypothesis by exhaustive replay.

| Normalized sum | 38-point cores | Maximum extension 38 | 39 | 40 | 41 | 42 | ≥43 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 210 | 2,668,996 | 2,330,054 | 53,026 | 279,572 | 3,004 | 3,340 | 0 |
| 211 | 4,777,056 | 4,079,974 | 48,496 | 635,561 | 2,482 | 10,543 | 0 |

The enumerator projects each physical progression onto the reflection orbits
it meets. Two-orbit progressions give conflict edges. Three-orbit progressions
add an edge once an orbit is selected. In odd intervals the center cannot
belong to a nonsingleton symmetric 3-progression-free set because any reflected pair
has that center as midpoint. At each search node, the algorithm partitions
candidates into cliques of the current conflict graph. At most one new orbit
belongs to each clique. Enumerating the last chosen vertex in the resulting
ordering partitions the solutions without overlap.

The extension program tests every extension of each core C through cardinality 44.
An additional point belongs to [max C−211,min C+211]. Two old points
u,v rule out 2u−v, 2v−u, and (u+v)/2 if integral. For subsequent additions
the same tests prevent new triples, and every new pair satisfies the diameter
bound. Each reported maximum is capped at 44. Any larger solution would contain
a 44-point extension, so the last two empty cardinalities establish the stated
bound. The two programs' intermediate core lists use one-based coordinates.

## The fixed reflection of [1,212]

The largest reflection-invariant 3-progression-free set has 42 points. There
are exactly 52 such sets. Every one is maximal against even a single
unrestricted addition. The file cores42.txt gives their sorted left-half representatives
under x ↦ 213−x. Two separately implemented traversals returned the identical
52 lists of representatives, and also the same 34,527 lists of 20-pair cores.
Their canonical SHA-256 values are in checksums.json.

Cores.lean verifies that the list contains 52 distinct masks, that each mask
gives a 42-member symmetric progression-free set, and that every unrestricted
3-progression-free superset inside [1,212] equals the listed set. The
exhaustion of all 42-point symmetric possibilities is supplied by the C++
enumerations. The Lean proofs use only the standard three axioms.

For background, Ahmed, Dybizbański and Snevily studied a bi-symmetric greedy
construction for progression-free sets. This search enumerates every admissible
core and all its bounded-diameter extensions. [Published paper](https://doi.org/10.37236/3007)

## Reproduce

A C++20 compiler with unsigned 128-bit integers and Python 3 suffice. The
pipes avoid writing millions of cores to disk.

~~~sh
c++ -std=c++20 -O3 interval.cpp -o interval
c++ -std=c++20 -O3 diameter.cpp -o diameter
c++ -std=c++20 -O3 even_independent.cpp -o even_independent
python3 test.py
./interval 211 19 | ./diameter 211 44 211
./interval 212 19 | ./diameter 212 44 211
./interval 212 21 > cores-first.txt
echo '0 0 0' | ./even_independent 106 21 > cores-second.txt
~~~

The Python test independently enumerates every subset in 68 smaller interval/target
cases, testing all interval translations and comparing the full extension
histograms. To check the formal files, run the following commands from the
project's pinned formal-conjectures environment (Lean 4.33.1).

~~~sh
lake env lean Cores.lean
lake env lean Translate.lean
~~~
