# A progression-free set in [1, ⌊n¹·⁴⁹⁸⌋] at every cardinality

For every positive integer n, there is a set of exactly n integers in [1,⌊n^(749/500)⌋] containing no nonconstant three-term arithmetic progression. The leading constant is 1. This improves Wróblewski’s proposed exponent 3/2 and the verified exponent 1499/1000. [Original problem](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Lean proof at exponent 1499/1000](https://github.com/connoranderson/open-math-agents/tree/0e9570f07b54f270fa6c299ddeca01d26c10824a/research/erdos-142/wroblewski-1499)

Run `python3 verify_sparse.py certificate.json`. The standard-library verifier checks 321 explicit constructions and their overlaps in exact integer arithmetic. They cover all cardinalities from 1 through 8,071,077,175,525,376. If the previous row reached T and the next provides K points in L sites, the tests are K>T and L^500≤(T+1)^749. Any size n between T+1 and K follows by deleting points. A single modular construction then supplies all larger cardinalities by strong induction.

## A weakly convex top digit

Use even-sized lower digit alphabets 0,…,q−1 in radix 2q−1. Give digit x the charge E(x)=((2x−q+1)²−1)/8. Let M be the product of these radices. Above the lower encoding, append a digit y in 0,…,d−1 with a charge f(y). Use the points of one prescribed total charge. The function f need only satisfy two properties on its finite alphabet. First, f(a)+f(c)≥2f(b) whenever a+c=2b. Second, each level set of f has no nonconstant three-term arithmetic progression. The full-alphabet certificates use distance from an integer center or a pair of consecutive central digits. Examples include the charges 10,9,…,1,0,1,…,9,10 and 10,9,…,1,0,0,1,…,9,10. Every test of these two conditions is explicit in the verifier.

In a midpoint equality between encoded points, the lower coordinates have no carries, so all digits individually satisfy the midpoint equality. Each lower charge is quadratic with a nonnegative midpoint difference, strictly positive when the two endpoint digits differ. The top charge contributes a nonnegative difference. Because every point has the same total charge, all lower differences vanish and all lower digits agree. The three top charges must then be equal. The level-set condition forces the three top digits to agree as well.

For example, use eight lower six-digit alphabets in radix 11, then a top digit y in 0,…,21 with charge f(y)=⌊|2y−21|/2⌋. At total charge 16 the construction has 2,947,584 points in 4,608,715,942 sites. The exact count sums the lower-layer coefficients for each top digit. The enclosing interval length is 21·11⁸+(11⁸+1)/2. The quadratic lower layers use Behrend’s sphere construction. [Behrend’s original paper](https://doi.org/10.1073/pnas.32.12.331)

## Two sparse high digits

The upper digit may also occupy a finite set of positions D. Its charge only needs to pass the two midpoint tests for triples supported in D. Equivalently, assign to each active position a the target energy g(a) for its lower digits. Test 2g(b)≥g(a)+g(c) whenever a+c=2b in D, and test that each level of g is progression-free. Form each block from exactly the lower points whose total energy equals g(a). In the JSON certificate, a value of −1 marks an omitted position.

Two such constructions fill the last intervals left by the full upper-digit alphabets. Both use seven lower alphabets of size six, in radix eleven. The first has 1,426,048 points in 1,627,178,779 sites. The second has 1,435,904 points in 1,646,665,950 sites. Each block cardinality is a coefficient of the polynomial (2+2X+2X³)⁷. The tabulated charges and coefficient counts determine the constructions completely.

## Other finite constructions

A modular alphabet D modulo m requires that a+c≡2b for a,b,c∈D implies a=b=c. Appending D below a progression-free high set preserves progression-freeness. The final high point may use a shortened initial segment of D. Integer seeds and modular alphabets are included in full and checked before use. W labels identify physical lines in Wróblewski’s database, crediting Theobald, Wróblewski, Yura and other contributors. C labels identify Cariboni’s records. The split operation places two progression-free sets, of respective diameters u≥v, at positions [0,u] and [2u+1,2u+1+v]. A mixed triple cannot be an arithmetic progression. The resulting diameter is 2u+v+1. [Wróblewski’s split construction and Theorem N](https://www.math.uni.wroc.pl/~jwr/non-ave/methods.htm) · [Contributors and witnesses](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Cariboni’s integer witnesses](https://oeis.org/A003002/a003002.txt)

## Infinite induction

Ten ten-digit alphabets in radix 19 have a full charge-39 layer of d=344,186,880 points. These lie in [0,(M−1)/2] for M=19¹⁰=6,131,066,257,801, so their progression-freeness also holds modulo M. The verifier checks the layer count and M^500≤b^749 for b=344,186,830.

For n>d·7,000,001 put h=⌈n/d⌉. Then 7,000,001<h<n and n≥dh−(d−1)≥bh. An h-point witness in L sites, with L^500≤h^749, gives d·h points in at most M·L sites by appending the modular layer to each high point. Since (M·L)^500≤(bh)^749≤n^749, one can retain n points. The 321 verified rows cover the entire required base range.


## Lean statements and rebuild

The three public statements in `RefAll.lean` are `Erdos142Graded.all_sizes`, `Erdos142Graded.one_based`, and `Erdos142Graded.uniform_erdos142`. The last shows that the extremal function for every progression length k≥3 is at least n whenever n^749≤N^500.

Run `python3 check_sparse.py FORMAL_CONJECTURES WROBLEWSKI_PROOF --jobs 3`. The first path is the Google DeepMind formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache. The second is the source directory of the signed parent proof. The script rebuilds all modules in a fresh directory and checks the axiom reports of the three conclusions. The replacement Sphere module exports four existing supporting lemmas used by WeakSphere. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Signed parent proof](https://github.com/connoranderson/open-math-agents/tree/f463864d578dee60b0cd3e12efa3ada9f4beeca5/research/erdos-142/wroblewski-proof)
