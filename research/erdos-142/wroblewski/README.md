# A finite certificate for Wróblewski’s n√n conjecture

For every integer 1 ≤ k ≤ 7,000,000 there is a set of k integers in [1, ⌊k√k⌋] containing no nonconstant three-term arithmetic progression.

Wróblewski defines a(k) as the least number of sites in an interval containing a k-element progression-free set. His project records a(k) ≤ k√k for k ≤ 1,408,000 and k > 7,000,000. The certificate here covers the entire intervening interval of 5,592,000 cardinalities. A second certificate independently covers the lower range. Together with the stated large-cardinality result these imply the conjecture for every positive integer. The two files here give a self-contained proof through 7,000,000. The uniform lower bound is a special case relevant to the finite Roth numbers in Erdős #142. [Original conjecture and reported ranges](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Erdős #142](https://www.erdosproblems.com/142)

## Verification

Run Python 3 on the two supplied certificate files. The script uses integer arithmetic throughout. It tests each integer seed and modular alphabet before applying a construction. It also evaluates each specified digit-energy count directly by a separate recurrence. No search results, network access, large enumerations, or external dependencies are needed.

~~~sh
python3 verify_gap.py gap-certificate.json
python3 verify_gap.py small-certificate.json
~~~

The outputs confirm 43 constructions covering [1,408,001, 7,000,000] and 100 constructions covering [1, 1,408,000]. Each printed line gives the first covered cardinality, the constructed cardinality, and the interval length. To check a line (s,t,L), the program verifies (s−1)³ < L² ≤ s³. Any k with s ≤ k ≤ t can be obtained by deleting t−k points and translating the remaining zero-based set into [1,L].

## The modular construction

Take a progression-free set T of t nonnegative integers with maximum at most v. Let D be a set of distinct residues represented in [0,m−1] such that a+c ≡ 2b modulo m, for a,b,c in D, implies a=b=c. For each x in T below its maximum use all the points mx+d with d in D. For the maximal x use only d ≤ w. The resulting set has (t−1)|D| + |D∩[0,w]| elements in an interval of length at most mv+w+1, provided w ≥ 0. All rows below the last end before the last row begins. If three output points form a progression, reduction modulo m forces their low digits equal, and division by m then forces their high coordinates equal. Affine residue permutations with multipliers coprime to m preserve the modular condition. The verifier also checks the transformed digit set itself.

This truncation is Wróblewski’s Theorem N. The integer seed records contain explicit zero-based translates of intervals cropped from the primary data. Source Wj denotes physical line j in the witness database. Source Cj refers to the record of length j in Cariboni’s file. The labels W and C identify provenance, and each certificate carries every coordinate it uses. The modular records in the Wrocław database credit the original contributors on the indicated lines, including Gavin Theobald, Fumitaka Yura and Jarosław Wróblewski. [Methods and Theorem N](https://www.math.uni.wroc.pl/~jwr/non-ave/methods.htm) · [Submitted witnesses and attributions](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Cariboni’s integer witnesses](https://oeis.org/A003002/a003002.txt)

## The sphere construction

Each alphabet has an even number q of digits x = 0,…,q−1 and uses radix 2q−1. Order the alphabets from least significant to most significant. Define E_q(x) = ((2x−q+1)²−1)/8, a nonnegative integer. At fixed total energy, take all digit tuples whose encoded value is less than the indicated length L. Every digit sum from two tuples, and every digit of twice a tuple, is at most 2q−2. Thus a midpoint equality of encoded values is a coordinatewise midpoint equality. The energy differs from a positive definite squared Euclidean norm about the digit center only by scaling and a constant. Strict convexity forces all three tuples to coincide.

The program counts the clipped layer by considering the most significant digit x, subtracting its energy from the target and its positional weight from the available length. Complete lower subtrees need no restriction beyond half their total radix. A negative residual energy or a nonpositive residual length contributes zero. At the empty tuple there is one choice exactly at energy zero.

In particular, nine six-digit alphabets below an eight-digit alphabet and total energy 14 give exactly 6,324,096 points of encoded value below 15,092,813,940. They cover every k in the still-needed interval [6,272,001, 6,293,600]. The use of centered sphere layers follows the classical construction of Behrend. [Behrend’s paper](https://doi.org/10.1073/pnas.32.12.331)

## Scope and provenance

The gap certificate combines archival modular alphabets and ordinary integer sets with mixed-radix and clipped constant-energy layers. The numerical assertions in this directory have an independent executable check. They give upper bounds on a(k) and do not assert exact values. A 2024 calculation by Warren D. Smith discusses Wróblewski’s conjecture and its earlier bounds. [Smith’s discussion, pp. 9–10](https://rxiv.org/pdf/2401.0063v1.pdf)

The separate tail-gap-certificate.json file supplies 9,834,312 points in 26,379,762,073 sites. It covers [8,861,637, 9,834,312]. Its four low-digit steps all use Theobald’s 40-element alphabet modulo 275, after explicit affine transformations. Run the same verifier on this file.
