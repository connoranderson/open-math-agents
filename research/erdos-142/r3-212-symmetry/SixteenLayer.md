# A 44-point candidate has at most 15 pairs at every sum

Let A be a set of at least 44 integers, of diameter at most 211, with no nonconstant three-term arithmetic progression. For every s, there are at most 15 distinct unordered pairs a < b in A with a+b=s. In particular, every reflection of a 44-point candidate in [1,212] leaves at least 14 of its points unmatched. The existence of such a candidate remains open. [Ergezer’s problem and 43-point witness](https://arxiv.org/abs/2606.04016)

The earlier exhaustive enumeration excludes 17 or more pairs in any set of at least 43 points. The present computations exclude exactly 16 pairs in a 44-point set. If a larger set with exactly 16 pairs exists, select the 32 paired points and any 12 other points. This preserves the 16 pairs, progression-freeness, and the diameter bound. A point at s/2 cannot accompany any of the pairs, since it would be the midpoint of a nonconstant progression. [Earlier 17-pair layer and search argument](https://github.com/connoranderson/open-math-agents/blob/8f3a4ee37ebc620781abe121edef899974fa9721/research/erdos-142/r3-212-symmetry/SeventeenLayer.md)

The program enumerates all sixteen radii of reflected pairs in doubled coordinates and tests whether twelve additional distinct singleton radii admit simultaneous choices of signs. Diameter and progression-freeness are enforced throughout. Pair counts apply to every integer sum, including odd sums whose centers are half-integers. These runs do not need the known bound for 211 sites or any forced endpoints.

| Center | Core search nodes | Pruned by singleton count | Cores reaching singleton search | Result |
| --- | ---: | ---: | ---: | --- |
| Integer | 58,737,321,697 | 25,837,280,981 | 5,333 | Unsatisfiable |
| Half-integer | 54,526,269,300 | 24,972,643,206 | 8,581 | Unsatisfiable |

This gives a native exhaustive computation over 113,263,590,997 search nodes. The validator independently enumerated every subset on diameters 3 through 14 and checked all 202 selected exact-pair decisions and any emitted witness. Run the following in this directory to reproduce the computations.

~~~sh
c++ -O3 -std=c++20 exact_layer.cpp -o exact_layer
python3 test_layer.py
./exact_layer 211 0 16 44
./exact_layer 211 1 16 44
~~~

There are 946 unordered distinct pairs in a 44-point set. At most 15 share any sum, so these pairs give at least 64 different sums. The 44 diagonal sums 2a are all different and cannot equal any distinct-pair sum. Consequently |A+A| is at least 108.
