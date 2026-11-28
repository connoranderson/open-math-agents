# At most 16 strict pairs for every sum

If A is a set of at least 43 integers of diameter at most 211 and contains no nonconstant three-term arithmetic progression, then each integer s has at most 16 distinct unordered representations s=a+b with a,b∈A and a<b. A 43-point set therefore has at least eleven points that do not belong to any such pair, for every s. A hypothetical 44-point set in a 212-site interval has at least twelve.

The earlier symmetric-core enumeration ruled out 18 pairs for any s. The two computations here rule out exactly 17. If A has more than 43 points and exactly 17 pairs for s, keep their 34 points and any nine other points. The resulting 43-point subset still has exactly 17 pairs. [Earlier bound and the general obstruction](https://github.com/connoranderson/open-math-agents/blob/5db4bc64c52fbe5766756447cd3b81cf7f6c04d1/research/erdos-142/r3-212-symmetry/NextLayer.md)

Write the centered coordinates as 2a−s. Every paired radius u contributes both −u and u. Its parity is determined by s, and u≤211. The centered point zero cannot occur together with a reflected pair in a progression-free set. An unpaired radius can extend beyond the paired core, but if u is paired then every radius v in the entire set satisfies u+v≤422. The search enforces this necessary diameter condition without specifying where the interval starts.

The program explicitly enumerates all progressions in the potential paired core. A progression supported on two orbits gives an incompatible pair of radii. A progression supported on three orbits forbids the third radius once the other two are chosen. Greedy coloring bounds the remaining independent-set size in the pairwise conflict graph. For each selected pair of orbits we also rule out all singleton candidates completing a progression with two selected points. Reflection invariance makes admissibility identical for the two signs at this stage. A node must leave enough distinct candidate radii for the remaining pairs and all nine singletons. At a complete seventeen-pair core, the program examines both signs of each candidate and explicitly tests progression-freeness and diameter among the actual points. Reflection permits fixing the sign of the first singleton.

| Center | Core search nodes | Pruned by singleton count | Cores reaching singleton search | Result |
| --- | ---: | ---: | ---: | --- |
| Integer | 28,374,452,971 | 4,918,309,574 | 547 | Unsatisfiable |
| Half-integer | 26,866,017,234 | 5,128,423,207 | 991 | Unsatisfiable |

These are exhaustive native computations. The small-case verifier independently enumerates every progression-free subset on diameters 3 through 14, including every possible center, and checks 202 exact-pair decisions as well as any emitted witness.

~~~sh
c++ -O3 -std=c++20 exact_layer.cpp -o exact_layer
python3 test_layer.py
./exact_layer 211 0 17 43
./exact_layer 211 1 17 43
~~~
