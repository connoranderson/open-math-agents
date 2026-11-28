# Excluding the 12-point restrictions at length 212

Every 44-element 3-progression-free subset of [1,212] must meet the union
of [1,9], [103,110] and [204,212] in at most 11 points. Removing the 32
excluded 12-point cases leaves 7,284 of the 7,316 canonical assignments from
the original cover.

The kernel computes that exactly 32 canonical masks have weight 12, and the
generator gives no higher weight. For each of the 32, a complete native
extension search checks all 8,006 subcases in total. The 10,772,251,847 nodes
count calls of the native recursive search. These searches start from the
pinned membership and nonmembership decisions and test all extensions
directly, without any tabulated bounds. The coverage of the original 7,316
assignments still uses the three listed smaller Roth-number values.

The file heavy-results.tsv gives the original canonical ID, number of subcases,
and nodes for each exclusion. Compile the neighboring checker and run the
following from the cover directory:

~~~sh
c++ -std=c++20 -O3 ../r3-212/checker.cpp -o checker
python3 heaviest.py
~~~

WeightCount.lean imports the existing Cover.lean. The numeric result
uses propext alone. The native exclusions and coverage do not determine the
unrestricted value r₃(212).
