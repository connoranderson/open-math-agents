# A local obstruction around the published 43-point witness

Let S be the 43-point progression-free set in Mehmet Ergezer’s N212_K43_witness.json, in precisely its published coordinates. Two independent search runs give these restrictions on any progression-free set A of at least 44 integers.

* If A ⊆ [1,212], then |A ∩ S| ≤ 29.
* If A has diameter at most 211, then |A ∩ (S+t)| ≤ 30 for every integer t. This also holds for all translates of −S.

These are exhaustive native computations. They exclude improvements near this particular witness. [Ergezer’s exact input](https://github.com/memoatwit/erdos_1194/blob/main/erdos_r3/results/N212_K43_witness.json) · [Ergezer’s frontier paper](https://arxiv.org/abs/2606.04016)

Write a proposed improved set as (S∖D) ∪ T. For each x in T, every two old points forming a progression with x give an obstruction edge that D must meet. Two points in T force deletion of every old point forming a progression with the pair. Finally T itself must be progression-free. The equivalence is proved in Exchange.lean and checked with only propext, Classical.choice and Quot.sound.

The search stores the antichain of minimal possible deletions, bounded by the requested radius. A new point is considered only if its obstruction graph has a vertex cover within this radius. The program enumerates all minimal covers by taking an uncovered edge and branching on its two endpoints. It unions these covers with each previous deletion set and with all old completions forced by two new points. A deletion set containing another may be dropped, since a subsequent extension can use the smaller deletion set. Each new-point subset appears in a unique increasing order. A branch succeeds as soon as the number of new points exceeds the number of deletions. The program independently checks every reported improvement for progressions before returning.

For the variable-interval search, write s₁<⋯<s₄₃ for the old coordinates. If at most r old points are lost and the diameter is D, every new point belongs to [s₄₃₋ᵣ−D,s₁₊ᵣ+D]. An old point at distance greater than D from a chosen new point must be deleted. Pairs of new points farther apart than D are excluded. These conditions account for all interval placements. Translating and reflecting a candidate A proves the stated cross-correlation bound.

| Ambient condition | Maximum deletions | New-point subsets visited | Deletion unions examined | Result |
| --- | ---: | ---: | ---: | --- |
| [1,212] | 13 | 151,182,915 | 317,710,253,162 | No 44-set |
| Arbitrary diameter 211 | 12 | 43,119,638 | 89,302,597,678 | No 44-set |

Reproduce with a C++20 compiler and Python 3.

~~~sh
c++ -std=c++20 -O3 radius.cpp -o radius
python3 test_radius.py
python3 test_diameter.py
./radius 212 13 1 < source43.txt
./radius 212 12 1 211 < source43.txt
~~~

The two Python checks compare 747 fixed-interval and 323 variable-interval decisions to independently enumerated complete families of progression-free subsets on small intervals. The counts above concern witnesses with at least 44 points, since any step that gains one point already triggers success.
