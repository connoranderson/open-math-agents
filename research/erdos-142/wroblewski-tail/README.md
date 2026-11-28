# A constructive proof of Wróblewski’s bound for every positive integer

For each positive integer n, one can choose n distinct integers from 1 through ⌊n√n⌋ without three of the chosen integers forming a nonconstant arithmetic progression. This directory proves the claim for n ≥ 7,000,001. The accompanying finite certificates cover 1 through 7,000,000, including the gap between the two ranges in Wróblewski’s original account. Together the constructions prove the stated bound for every positive integer. [Finite certificates, verifier, and credits](https://github.com/connoranderson/open-math-agents/tree/3ee5a65a9141923c34732a77ecc86c2dd8e9145c/research/erdos-142/wroblewski) · [Wróblewski’s statement](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm)

## The 56 finite witnesses

Take digit alphabets of even sizes q, with digits 0 through q−1 and radix 2q−1. The JSON lists the least significant alphabet first. Assign digit x energy ((2x−q+1)²−1)/8. Retain tuples of one specified total energy whose encoded values lie between the two stated inclusive endpoints. Their encodings form a progression-free set. Indeed, the equality a+c=2b has no carries in any coordinate, so b is the midpoint of a and c coordinatewise. Since the three energy sums agree, strict convexity of squared Euclidean distance to the vector of digit centers forces a=b=c. Restriction to a subinterval and translation preserve this property. [Behrend’s sphere construction](https://doi.org/10.1073/pnas.32.12.331)

The verifier counts a layer below an inclusive cutoff by splitting on the most significant digit and recursing on the residual energy and cutoff. Subtracting two prefix counts gives the cardinality in each row. A row with count c, width L, and first cardinality f supplies a witness for all f ≤ n ≤ c when L² ≤ f³. Delete surplus points and shift the retained set into [1,L].

The 56 verified rows cover 7,000,001 through 41,947,068,157,231,104 without a gap. The induction below requires only the part up to 2,409,308,504,186,880.

## The infinite step

Use ten alphabets of size ten. The full layer at energy 39 has d = 344,186,880 encodings, all between 0 and (M−1)/2, where M = 19¹⁰ = 6,131,066,257,801. Its count is the coefficient of X³⁹ in (2+2X+2X³+2X⁶+2X¹⁰)¹⁰. Write D for these encodings. A modular midpoint equality in D modulo M is an ordinary midpoint equality, since both sides have representatives between 0 and M−1. Hence D also has the required modular progression-free property.

Set b = 334,983,956. Integer arithmetic gives M² ≤ b³, b < d, and (d−b)·7,000,001 ≥ d−1. For n > d·7,000,001 put q = ⌈n/d⌉. Then 7,000,001 ≤ q < n and n ≥ dq−(d−1) ≥ bq. Strong induction provides q progression-free integers W in [0,L−1] with L² ≤ q³. The set {Mw+x ∣ w∈W, x∈D} contains dq ≥ n elements in [0,ML−1]. Reduction of a midpoint equality modulo M gives equality of its digit residues, followed by equality of the three upper coordinates. Thus the product is progression-free. Finally,

    (ML)² ≤ M²q³ ≤ (bq)³ ≤ n³.

Selecting n points and adding one gives the claimed interval in the original one-based convention.

## Reproduction and formal verification

Run `python3 verify_tail.py` from this directory with the adjacent JSON file. All counts and inequalities use exact integer arithmetic. For the separate lower certificate run `python3 verify_gap.py small-certificate.json` and `python3 verify_gap.py gap-certificate.json` in the linked finite-certificate directory.

The pinned Lean kernel has checked the modular product and `all_large_of_seed`, the induction from a finite seed and a fixed digit witness. Run `lake env lean -o Modular.olean Modular.lean` followed by `lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean Tail.lean'` with the event’s pinned Mathlib environment available. The 56 numerical rows in this version have been checked by the Python verifier. The general asymptotic question in Erdős 142 remains open.
