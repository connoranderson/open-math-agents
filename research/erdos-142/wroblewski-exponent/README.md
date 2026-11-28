# A uniform exponent below three halves

Let a(n) be the least length of an interval containing n integers with no nonconstant three-term arithmetic progression. For every positive integer n, the constructions in this directory give

\[a(n) \le n^{7499/5000} = n^{3/2-1/5000}.\]

This strengthens the exponent in Wróblewski’s question by an explicit amount while retaining the constant 1 at every cardinality. This directory contains a Lean proof of the strengthened bound, together with an independently implemented exact integer verifier. [Wróblewski’s question](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Lean proof through seven million](https://github.com/connoranderson/open-math-agents/tree/bd76ad5f7e78bbe51d97fc66004db32533001f0c/research/erdos-142/wroblewski) · [Infinite-tail construction](https://github.com/connoranderson/open-math-agents/tree/d4032c6ec03b827cf3393165b882d94e942c3aad/research/erdos-142/wroblewski-tail)

## Verification

Run `python3 verify_power.py certificate.json`. The verifier uses the Python standard library, direct tests of integer and modular progressions, and a finite recurrence for the sphere layers. Every comparison involving the displayed exponent uses integer powers. The 254 construction rows cover all positive cardinalities through 41,947,068,157,231,104. For a row providing K points in L sites, after the previous row reached T, the verifier checks K > T and L⁵⁰⁰⁰ ≤ (T+1)⁷⁴⁹⁹. Deleting surplus points then supplies every size from T+1 through K. The rows are explicit constructions, so this use of a large numerical range does not require iterating through its individual cardinalities.

An ordinary seed gives its full list of points. A digit row places copies of a modular progression-free alphabet D in the fibers of a progression-free high set. It truncates the digits above the largest high point at the recorded cutoff. For a modular progression-free alphabet all three low digits in any progression must coincide. Once they are equal the three high digits form a progression too. The archived integer sets and modular alphabets are credited by their source labels in the certificate. W refers to the physical line in the Wrocław witness database, including work of Theobald, Wróblewski, Yura and other credited contributors. C refers to a record in Cariboni’s file. [Contributors and digit sets](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Cariboni’s integer sets](https://oeis.org/A003002/a003002.txt) · [Wróblewski’s Theorem N](https://www.math.uni.wroc.pl/~jwr/non-ave/methods.htm)

A sphere row records the numbers of allowed digits q, their fixed total energy, and the retained interval. Each digit runs from 0 to q−1 in radix 2q−1, ordered least significant first. Its energy is ((2x−q+1)²−1)/8. There are no carries in a three-term midpoint equality. A coordinatewise midpoint of two vectors of the same squared distance from the digit center lies strictly closer to the center unless the endpoints coincide. The verifier counts the layer restricted to an inclusive interval [a,b] by subtracting the two exact prefix counts at a and b+1. Translating by −a gives the stated interval length. [Behrend’s original construction](https://doi.org/10.1073/pnas.32.12.331)

## Lean proof

`Erdos142Power.one_based` gives exactly n points in [1,⌊n^(7499/5000)⌋] for each positive n. `Erdos142Power.uniform_erdos142` gives an event-specific consequence for every progression length k≥3. Whenever n^7499≤N^5000, the largest k-progression-free subset of [1,N] has cardinality at least n. Both conclusions and the intermediate theorem `Erdos142Power.all_sizes` depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The eight supplemental Lean files import the signed source archive for the original exponent. To rebuild in a fresh temporary directory with its dependencies, run the following command with the indicated pinned Lean checkout and original proof directory. [Original Lean modules](https://github.com/connoranderson/open-math-agents/tree/f463864d578dee60b0cd3e12efa3ada9f4beeca5/research/erdos-142/wroblewski-proof) · [Pinned Lean checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

~~~sh
python3 check_power.py /path/to/formal-conjectures /path/to/wroblewski-proof --jobs 3
~~~

## The infinite range

Let P=7499 and Q=5000. Use ten ten-digit alphabets in radix 19 at total energy 39. Their encodings give d=344,186,880 distinct progression-free digits in [0,(M−1)/2] for M=19¹⁰=6,131,066,257,801. This location makes every modular midpoint equality an ordinary equality. The verifier counts the layer directly and checks M^Q ≤ b^P for b=344,186,830.

For n>d·7,000,001, set h=⌈n/d⌉. Then 7,000,001<h<n, and n≥d·h−(d−1)≥b·h because (d−b)·7,000,001≥d−1. By strong induction choose h progression-free high points in L sites with L^Q≤h^P. Append every one of the d low digits to each point in radix M. This gives at least n progression-free points in at most M·L sites, and (M·L)^Q≤(b·h)^P≤n^P. The verified finite rows pass the induction threshold. This completes the all-cardinality proof.
