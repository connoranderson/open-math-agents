# Wróblewski’s n√n conjecture

**Theorem.** For every positive integer n, the integers from 1 through ⌊n√n⌋ contain an n-element subset with no nonconstant three-term arithmetic progression.

Wróblewski’s project gives the bound for n ≤ 1,408,000 and n > 7,000,000. The proof here covers all three ranges, including the 5,592,000 intermediate cardinalities, afresh from explicit witnesses. It uses the published integer and modular examples of the original search participants. [Wróblewski’s conjecture](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Witnesses and original contributors](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Cariboni’s sets](https://oeis.org/A003002/a003002.txt)

The main theorem, `Erdos142Nroot.wroblewski`, produces a finite set A of cardinality n. Every x in A is positive and satisfies x² ≤ n³, which is exactly the stated endpoint after rounding. `ThreeAPFree` is Mathlib’s definition. A second statement, `uniform_erdos142`, uses the event’s own extremal function and gives n ≤ rₖ(N) for every k ≥ 3 and every n³ ≤ N². Thus it gives the explicit lower bound ⌊N^(2/3)⌋ at every interval length. The order of magnitude asked for in Erdős 142 remains open. [All three final statements](AllSizes.lean)

## Construction

For the first seven million cardinalities, 143 explicit recipes combine small integer sets, products with modular progression-free digit alphabets, and cropped layers of constant quadratic energy. In a digit product, reducing a midpoint identity modulo the low radix forces equality of the low digits; the high coordinates then coincide. A partially filled last fiber permits intermediate sizes. [Finite constructions and independent verifier](https://github.com/connoranderson/open-math-agents/tree/bd76ad5f7e78bbe51d97fc66004db32533001f0c/research/erdos-142/wroblewski)

For the remaining sizes, 56 further layers provide a contiguous finite induction base. With an even alphabet of size q, digit x contributes energy ((2x−q+1)²−1)/8. The radix 2q−1 prevents carries in a midpoint equality. Strict convexity forces a progression in a single energy layer to be constant. Each layer can be cropped to an interval and shifted. Lean verifies the exact counts by digit recursion or carry-free polynomial coefficient extraction. [Sphere construction and all 56 rows in JSON](https://github.com/connoranderson/open-math-agents/tree/d4032c6ec03b827cf3393165b882d94e942c3aad/research/erdos-142/wroblewski-tail)

For the infinite step take ten alphabets of size ten. The energy-39 layer gives d = 344,186,880 digits modulo M = 19¹⁰ = 6,131,066,257,801. All digits lie between zero and (M−1)/2, so modular midpoint equalities lift to ordinary ones. For n > 7,000,001d, let q = ⌈n/d⌉ and take a q-element witness from the induction hypothesis. The product has dq ≥ n points and interval length at most M times the old length. Since M² ≤ 334,983,956³ and 334,983,956q ≤ n, the new length squared is at most n³. Delete any surplus points. [Induction](Tail.lean) · [Verified seed range](TailRows.lean)

## Verification

The complete source is in this directory. The three final declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. Lean verifies the finite witnesses, their coverage, the infinite induction, and the translation to the original one-based interval. No SAT solver or external table of claimed bounds is an assumption of the theorem.

With the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), its dependencies, and Lean 4.33.1 installed, run the following from this proof directory. The event corollary imports the pinned arithmetic-progression definitions. The script compiles the local modules in a fresh temporary directory.

```sh
python3 check_all.py /path/to/formal-conjectures --jobs 2
```
