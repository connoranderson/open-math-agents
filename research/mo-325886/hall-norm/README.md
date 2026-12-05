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

The Schur-basis identification linking these modules is proved in the manuscript. An end-to-end Lean proof of the original determinant limit remains open in the project.

## Exact arithmetic cross-check

Run `python3 check_coefficients.py 36` to enumerate 99,133 partition weights. Each coefficient is calculated independently from the squared Vandermonde weights and the logarithmic derivative of the conjectured product. The script uses the Python standard library.
