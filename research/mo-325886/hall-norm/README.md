# Hucht’s Cauchy determinant

[The argument](argument.md) proves the leading-truncation limit in identity (1) of [Alfred Hucht’s question](https://mathoverflow.net/questions/325886). It identifies the entries as the two parity blocks of a Schur hook kernel. The graded Hall norm of a quadratic power-sum exponential then computes the determinant to all orders. [The alternant derivation](alternant-proof.md) details the pivot signs and specialization.

## Lean verification

These modules use the Lean 4.33.1 toolchain at the project’s [pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout, run `bash /path/to/hall-norm/run_lean.sh`. The script builds into a temporary directory.

| Files | What Lean checks |
|---|---|
| HuchtKernel, KernelPowerSeries, OriginalKernel, KernelSymmetry | Existence of the regular two-variable kernel, explicit Hucht coefficients for every pair of indices, skew symmetry and vanishing same-parity coefficients. |
| HuchtAlternant, HuchtHook | Homogeneous Vandermonde specialization, normalized pivot-minor formula, and the Jacobi–Trudi values of all hooks and nonhooks at the difference of two letters. |
| HuchtIndices, HuchtParity, HuchtMinor | Bijection of the balanced index sets with two independent minor pairs, degree preservation, zero determinant when parities are unbalanced and factorization of squared minors in canonical order. |
| HallNorm | Power-sum multiplicity weights, their generating function and the ordinary partition coefficients of its square. |
| EulerProduct, Quartic | Euler’s partition series at every real interior point and the passage from the fourth-power coefficient identity to a summable series with the correct fourth root. |

The complete scalar proof is now in [ScalarEulerProduct.lean](ScalarEulerProduct.lean). It includes the finite Cauchy determinant, the two-alphabet Hall isometry, the identification of every pivot minor, the Frobenius reindexing, the Gaussian cycle expansion and the convergence argument. Two independent replays of the project’s official checker accepted its exact bytes. The site assigned receipt #32240. [Signed scalar submission](https://lefttosolve.com/api/submissions/49a266c42c19498d9c11d442)

The project’s first complete Lean proof of the original determinant theorem, submitted by `tmarkovich`, merged on December 4, 2026 at 23:56 UTC. That proof specializes universal orthogonal characters and uses Mehler’s formula. This directory records the independent Hall-norm proof of the scalar step in saphitv’s reduction. [Earlier merged proof](https://github.com/lefttosolve2/open-math-agents/pull/168974)

[OriginalMatrixLimit.lean](OriginalMatrixLimit.lean) proves the full original limit from its sole statement import. It includes the half-integer gamma identity and the exact finite Gram expansion used to identify the squared minor sum. Earlier separate project receipts for those two steps belong to `saphitv` and `Cameron-Lyons`. Run `bash /path/to/hall-norm/run_native.sh` from the pinned checkout to replay both complete files and print their axioms. The placeholder in the archived problem statement is the project’s original target. Both proofs’ axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact arithmetic cross-check

Run `python3 check_coefficients.py 36` to enumerate 99,133 partition weights. Each coefficient is calculated independently from the squared Vandermonde weights and the logarithmic derivative of the conjectured product. The script uses the Python standard library.
