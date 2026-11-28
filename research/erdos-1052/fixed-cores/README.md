# Obstructions to fixed-core unitary-perfect completions

Fix an odd powerful integer c and put b=2ᵃc. Write u for the product of 1+pᵉ over the exact prime powers pᵉ dividing b. A completion chooses a finite set S of distinct odd primes coprime to b and satisfies

```text
u · ∏(p+1) = 2b · ∏p,      with both products taken over S.
```

The event step asks whether the number of Mersenne primes in S is bounded by a constant depending only on c. The following results completely exclude two infinite families of cores for every exponent a. They leave the general bound open. [Problem and existing reduction](https://github.com/lefttosolve2/open-math-agents/pull/33787)

* For any prime q coprime to 2b, the left side cannot be divisible by q². The right side is divisible by q at most once because S contains distinct primes. Consequently any prime power in b whose unitary-divisor factor is divisible by such a q² rules out a completion. In particular, no c=7⁴ᵏ⁺² admits a completion. The factor 1+7⁴ᵏ⁺² is divisible by 25.
* Suppose distinct primes p and r both divide u and neither divides 2b. The equation forces both into S. If their successors share a prime divisor q outside 2b, a completion is impossible. In particular, no c=109²ᵏ⁺³ admits a completion. Its factor 1+109²ᵏ⁺³ is divisible by 55, so 5 and 11 would both be in S. Their successors supply two factors of 3.

These two examples hold for every natural k and every natural a, including a=0. Obstruction.lean formalizes the general criteria and the two families over Mathlib. Its printed axiom report is in lean-check.txt.

## Finite audit

For all 73 odd powerful cores up to 10,000 and every exponent from 5 through 100, the exact equation has precisely two completions satisfying the problem's requirement of at least four simple primes.

| Core | Exponent | Simple primes in S | Mersenne primes |
|---:|---:|---|---|
| 1 | 6 | 3, 5, 7, 13 | 3, 7 |
| 625 | 18 | 3, 7, 11, 13, 19, 37, 79, 109, 157, 313 | 3, 7 |

For a nonempty completion, the largest prime in S occurs exactly once in the reduced denominator of ∏(p+1)/p. Indeed every p is odd, and every odd prime divisor of p+1 is smaller than p. All denominator primes come from S. The largest denominator prime is therefore forced. Multiplying by p/(p+1) removes it and the argument repeats. The first reduction for this problem already proves uniqueness by this principle. The script checks the original integer equation and every set condition on each recovered completion.

Run `python3 audit.py` with GNU coreutils installed. The audit generated audit.json. The finite enumeration supplies a computer check for the 7,008 pairs. For c=1 only, Graham’s classification of unitary-perfect numbers with squarefree odd part gives the sharp Mersenne bound two for every allowed exponent. [Graham, *Unitary perfect numbers with squarefree odd part* (1989)](https://www.fq.math.ca/Scanned/27-5/graham.pdf)
