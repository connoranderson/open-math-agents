# Exponent 599/400 outside 786 cardinalities

For every positive integer n outside the inclusive interval [555,337, 556,122], there are exactly n integers in [1, ⌊n^(599/400)⌋] containing no nonconstant three-term arithmetic progression. For the 786 remaining cardinalities, the existing uniform theorem gives the exponent 647/432. A witness at exponent 599/400 for each of these cardinalities would suffice to extend the sharper bound to every n. [Uniform theorem](https://github.com/connoranderson/open-math-agents/tree/59ceb31bfd8e32731b6e177732eac35636cfb49c/research/erdos-142/wroblewski-647-432) · [Wróblewski’s original question](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm)

## Finite constructions

The integer verifier replays 262 rows. They cover every cardinality through 51,718,605,749,551,104 outside the stated interval. A row certifies K progression-free points in L sites. A subset of size n fits the requested interval whenever n ≤ K and L^400 ≤ n^599. The constructions include modular products, separated unions, and clipped mixed-radix spheres. Four explicit fringe sets give 2,567 points in 101,751 sites, 2,570 in 102,572, 2,571 in 102,851, and 5,057 in 281,978. Their integer coordinates and the recorded sources of the initial sets are in `certificate.json`. [Wrocław database and contributor credits](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Cariboni’s witnesses](https://oeis.org/A003002/a003002.txt) · [Wróblewski’s methods](https://www.math.uni.wroc.pl/~jwr/non-ave/methods.htm) · [Behrend’s sphere construction](https://doi.org/10.1073/pnas.32.12.331)

## Infinite induction

The charge-26 layer of eleven size-eight alphabets in radix 15 is progression-free modulo M = 15¹¹ and has d = 447,000,576 points. With b = 447,000,512, direct integer arithmetic gives M^400 ≤ b^599. For n > 7,000,001d, choose h = ⌈n/d⌉. Then h > 7,000,001 lies above the exception interval, h < n, and bh ≤ n. The modular product of the d-point sphere with a size-h witness of length L gives at least n points inside ML sites, where (ML)^400 ≤ (bh)^599 ≤ n^599. Selecting n points proves the induction step.

## Verification

Run `python3 verify_punctured.py certificate.json` to check the integer construction chain. Run `python3 check_merged.py FORMAL_CONJECTURES WROBLEWSKI_PROOF --jobs 3` to rebuild the Lean proof in an empty directory using the pinned checkout and original proof sources. All three audited theorems in `RefAll.lean` take the hypothesis `Erdos142Graded.Good n`, defined as `n < 555337 ∨ 556122 < n`. The theorem `one_based` gives exactly n points. The theorem `uniform_erdos142` gives n ≤ maxCard k N for k ≥ 3 whenever n^599 ≤ N^400 and Good n holds. [Pinned Lean project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Parent proof sources](https://github.com/connoranderson/open-math-agents/tree/f463864d578dee60b0cd3e12efa3ada9f4beeca5/research/erdos-142/wroblewski-proof)
