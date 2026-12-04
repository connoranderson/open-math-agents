# A uniform exponent of 7487/5000 for three-term progression-free sets

For every positive integer n there exists a set of exactly n integers in [1, ⌊n^(7487/5000)⌋] containing no nonconstant three-term arithmetic progression. The exponent is 1.4974. For each k ≥ 3, the extremal function rₖ(N) is therefore at least n whenever n^7487 ≤ N^5000.

Jarosław Wróblewski proposed the all-size exponent 3/2 and recorded the ranges n ≤ 1,408,000 and n > 7,000,000. This certificate continues the signed constructions and Lean formalization prepared for @connoranderson with OpenAI Codex. It uses integer and modular examples from Wróblewski’s project and its contributors. [Wróblewski’s conjecture](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Original examples and credits](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT)

## Finite constructions

The certificate supplies 189 finite sets. Their cardinalities and spans cover every positive n through 62,016,768,000. A set of K points in L sites suffices for n whenever n ≤ K and L^5000 ≤ n^7487. Each recorded witness uses explicit integer points, a product with a progression-free modular digit set, a separated union, a subset of a previously constructed set, or a constant-energy mixed-radix layer. These constructions extend the previous certificate for exponent 599/400. [Previous proof and references](https://github.com/connoranderson/open-math-agents/tree/83de8336d048b9283337e386c386a5639e02a42f/research/erdos-142/wroblewski-599-all) · [Wróblewski’s database and contributor credits](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT)

Three finite constructions close the last intervals of the search. Compressing and repairing a separated union gave 13,903 heights in [0, 1,453,159]. A modular product with W234 supplies 556,120 points in 399,618,930 sites. Enlarging a previous 5,057-point height set gave 5,089 heights in [0, 282,802]. A product with W36 supplies 1,099,224 points in 1,099,820,608 sites. The final construction replaces 143 points in one residue class modulo 13 of an 899-point set by 147 points compatible with the other 756. Its 903 heights lie in [0, 22,082]. Two W234 products supply 1,444,800 points in 1,670,007,555 sites.

W234 supplies 40 digits modulo 275, and W36 supplies 216 digits modulo 3,889. Reducing a three-term progression modulo the corresponding modulus forces all three digits to agree. What remains is a progression of heights, which is constant.

## Extension to every size

The charge-26 layer of eleven eight-letter alphabets is progression-free modulo M = 15^11 = 8,649,755,859,375, and has d = 447,000,576 elements. Take b = 436,158,779. The integer inequalities M^5000 ≤ b^7487 and 42(d−b) ≥ d−1 hold. For n > 42d put q = ⌈n/d⌉. Then q < n and bq ≤ n ≤ dq. Combining a size-q witness with the digit layer supplies at least n points in a length that meets the requested power inequality. This yields strong induction from the certified finite range.

## Replay

Run `python3 verify.py` for an independent integer replay of every row, its coverage and the induction constants. The verifier uses Python’s standard library. It directly checks ordinary progression-freeness by intersection with reflected bitsets, tests modular triples, and recomputes the coefficients of the sphere layers.

Run `python3 verify_pairs.py` with a C++17 compiler for a second check of the underlying point sets. It compares all 505,688,289 pairs from the 122 distinct integer sets used across the certificates. For each pair of points a < b it tests whether 2b − a also belongs to the set.

## Computational certificates for the exponent 149/100

Independent exact-integer computation establishes the same conclusion with exponent 149/100 for positive n ≤ 70,840 and for every n ≥ 4,111,703. The small band is covered by 107 finite rows, and the large band by 78 finite rows followed by induction. Within the interval from 70,841 through 4,111,702, the verified component sets cover another 344,197 cardinalities in 29 disjoint intervals. Run `python3 coverage149.py` to reproduce the full list by exact integer comparison of the witness widths.

For the large band use the energy-43 layer of eleven size-ten alphabets in radix 19. It has d = 3,272,642,560 points modulo 116,490,258,898,219. With b = 2,757,165,438, the 100th power of the modulus is at most b^149. The induction takes n to ⌈n/d⌉ after the explicitly verified finite range reaches 4,111,703d. Some of the finite rows use a linear absolute-value charge in the upper digit and crop the resulting set to a translated interval. The last two small-cardinality products use 1,770 and 1,771 heights with 40 digits modulo 275. The five rows extending the large band crop a charge-26 layer with 28 top digits. Run `python3 verify_extensions.py` for the independent replay of both bands.

For a clean Lean rebuild run `python3 check_all.py FORMAL_CONJECTURES WROBLEWSKI_PROOF WROBLEWSKI_599_400 WROBLEWSKI_599_ALL --jobs 1` using the pinned project and the three named signed source directories. The public statements in `Uniform14974.lean` are `Erdos142Lift.all_sizes`, `Erdos142Lift.one_based` and `Erdos142Lift.uniform_erdos142`. The rebuild log records all 56 checked modules through the uniform theorem, with axiom reports for each of its three public statements. [Pinned Lean project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Original finite and induction lemmas](https://github.com/connoranderson/open-math-agents/tree/f463864d578dee60b0cd3e12efa3ada9f4beeca5/research/erdos-142/wroblewski-proof) · [Modular and geometric constructions](https://github.com/connoranderson/open-math-agents/tree/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400)
