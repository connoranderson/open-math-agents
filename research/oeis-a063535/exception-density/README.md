# Density of possible exceptions to OEIS A063535

Let a<b<c be consecutive primes. A063535 proposes that b²<ac exactly when a+c>2b. The implication from the product inequality to the sum inequality follows from (b−a)²≥0. Let E(X) count starting primes a≤X for which the two tests disagree. The file proves, without a prime-gap hypothesis,

    E(X) ≤ 2 (⌊√X⌋ + 1),
    E(X)/π(X) ≤ 16 log(X)/√X   for X≥128,
    E(X)/π(X) → 0.

If the tests disagree and g=b−a, then a≤g². Because a is prime, it cannot equal the square of its integer square root, so g>⌊√a⌋. Every later starting prime is at least b. Split each square block [t²,(t+1)²) after t²+t. Two numbers in the same half differ by at most t, so at most one can be an exceptional prime. The lower bound for π in the relative estimate is Mathlib’s Chebyshev.pi_ge.

The source compiles with Lean 4.33.1 in formal-conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From that checkout run `lake env lean /path/to/PrimeGapDensity.lean`. The proof audits its final declarations and uses the three standard axioms. Whether the exceptional set is empty remains open in this argument. [OEIS entry](https://oeis.org/A063535)
