# Descending windows and central binomial coefficients

For a nonnegative integer `k`, let `C(n) = choose(2n,n)` and let `W(n,k) = n(n−1)…(n−k)`. A governor number is a positive integer `t` for which `t` divides `C(t)`.

For any finite cutoff `B`, put `R = (k+2)(4k+4)` and `M = (B!)^R`. At every endpoint `n>k` with `M | n+1`, every prime `p≤B` satisfies both of the following inequalities.

- The exponent of `p` in the full product `W(n,k)` is at most its exponent in `C(n)`.
- For each `i≤k`, the exponent of `p` in `n−i` is at most its exponent in `C(n−i)`.

For `B=2k`, this implies an equivalence on the entire progression. The product `W(n,k)` divides `C(n)` if and only if the `k+1` consecutive integers from `n−k` through `n` are all governor numbers. For larger primes the proof uses the central-binomial recurrence to compare the valuations at a prime's unique block multiple and at the endpoint.

The exact Lean results are `Erdos396Window.local_progression`, `finite_prime_window`, and `governor_window_on_progression`. A governor run on the specified progression for every length remains an open sufficient condition for the full conjecture.

## Sources and verification

- [T. F. Bloom, Erdős problem 396](https://www.erdosproblems.com/396)
- [C. Pomerance, Divisors of the middle binomial coefficient, Theorem 4](https://math.dartmouth.edu/~carlp/catalan4.pdf)
- [J. Dehorty’s small-prime barrier and witness search](https://github.com/jdehorty/erdos396)
- [OEIS A375077](https://oeis.org/A375077)

The progression estimates and the Lean implementation were written by Connor Anderson with Codex. In the formal-conjectures checkout pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run `lake env lean /absolute/path/to/Window.lean`. Both axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
