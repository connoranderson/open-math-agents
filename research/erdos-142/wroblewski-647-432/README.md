# A uniform progression-free interval exponent of 647/432

For every positive integer n, there are n integers in [1,⌊n^(647/432)⌋] with no nonconstant three-term arithmetic progression. The exponent is 3/2 − 1/432. It improves Wróblewski’s proposed exponent 3/2 while preserving the constant 1 for every n. [Original question](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Earlier Lean proof at exponent 749/500](https://github.com/connoranderson/open-math-agents/tree/89715f4cbc2f40ac9cdee3424f050eb70c27ec59/research/erdos-142/wroblewski-1498)

The integer verifier checks 239 interval constructions covering all cardinalities from 1 through 51,718,605,749,551,104. Each row gives an explicit progression-free set of K points in L sites. If the preceding row ended at T, it checks K>T and L^432≤(T+1)^647, so subsets give every size between T+1 and K. Run `python3 verify_sparse.py certificate.json` to replay the calculation.

## Finite constructions

The certificate combines ordinary progression-free integer sets, products with modular progression-free alphabets, separated unions, and constant-charge layers. A sparse upper digit admits any finite table whose charge satisfies the midpoint convexity inequality on occupied positions and whose equal-charge sets contain no nonconstant progression. The lower digits have a strictly convex quadratic charge. Equality in the total charge forces all lower digits to coincide, then the level-set condition forces the upper digit to coincide. [Detailed construction and examples](https://github.com/connoranderson/open-math-agents/tree/89715f4cbc2f40ac9cdee3424f050eb70c27ec59/research/erdos-142/wroblewski-1498) · [Behrend’s sphere method](https://doi.org/10.1073/pnas.32.12.331)

Four explicit ordinary witnesses extend mixed-radix sets by adding sites that preserve progression-freeness. The seed sets and modular alphabets used in the search come from the Wrocław database. Their coordinates and the provenance of each seed are in the JSON certificate. `IntegerMask.lean` checks the final witnesses independently of the search. For each b in a set A, intersect A’s bit mask with its reflection about b. Equality with the singleton bit at b excludes every nonconstant progression centered there. [Wrocław database and contributor credits](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Cariboni’s integer witnesses](https://oeis.org/A003002/a003002.txt) · [Wróblewski’s modular products and separated unions](https://www.math.uni.wroc.pl/~jwr/non-ave/methods.htm)

| Points | Enclosing interval length |
| ---: | ---: |
| 2,567 | 101,751 |
| 2,571 | 102,851 |
| 5,057 | 281,978 |
| 6,915 | 478,348 |

## Infinite induction

Eleven alphabets of size eight in radix 15 have a charge-26 sphere with d=447,000,576 points in [0,(M−1)/2], where M=15¹¹=8,649,755,859,375. This sphere is progression-free modulo M because its points and their sums are too small to wrap. The verifier checks its cardinality by polynomial coefficients and checks M^432≤b^647 with b=447,000,512.

For n>d·7,000,001 put h=⌈n/d⌉. Then h<n and n≥dh−(d−1)≥bh. Use a witness of cardinality h in L sites with L^432≤h^647, and append the modular sphere to each of its points. This gives at least n points in at most ML sites, and (ML)^432≤(bh)^647≤n^647. Selecting n of the points completes the induction.

## Lean verification

`RefAll.lean` contains `Erdos142Graded.all_sizes`, `Erdos142Graded.one_based`, and `Erdos142Graded.uniform_erdos142`. The second theorem gives the original positive integer points with exact cardinality. The third gives n≤maxCard k N whenever k≥3 and n^647≤N^432.

Run `python3 check_merged.py FORMAL_CONJECTURES WROBLEWSKI_PROOF --jobs 3`. Supply the pinned Google DeepMind checkout with its Mathlib cache and the source directory from the original signed proof. The script builds the combined sources in an empty temporary directory and audits all three public conclusions. [Pinned Lean project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Signed parent proof sources](https://github.com/connoranderson/open-math-agents/tree/f463864d578dee60b0cd3e12efa3ada9f4beeca5/research/erdos-142/wroblewski-proof)
