# Simultaneous Boolean pattern counts

Write $B$ for a finite set of bit positions and $T$ for a finite set of tests. In test $i$, prescribe $m_i$ patterns, each specifying $w_i$ bits. The $m_i w_i$ positions used by that test must all be distinct. Tests can share positions, and different patterns can prescribe different bit values. For an assignment `ω : B → Bool`, let $S_i(ω)$ count the patterns of test $i$ that match all their prescribed bits.

The theorem `OMA.Orientation.simultaneous_patterns` says that for any positive real tolerances $t_i$ satisfying

$$
\sum_{i\in T,\ m_i>0} 2 \exp(-2t_i^2/m_i) < 1,
$$

there exists a single assignment $ω$ satisfying

$$
\left|S_i(ω)-m_i/2^{w_i}\right| < t_i \qquad (i\in T).
$$

Both inequalities are strict. A test with no patterns contributes zero to the sum. A width-zero pattern matches every assignment. The hypotheses allow empty sets of positions or tests. [Exact Lean statement](SimultaneousPatterns.lean)

## Proof

Equip `B → Bool` with the product of fair coin measures. Each width-$w_i$ pattern matches with probability $2^{-w_i}$. The indicators within a test are mutually independent because their sets of positions are disjoint. Hoeffding's inequality bounds the two tails of their sum by $2\exp(-2t_i^2/m_i)$ for $m_i>0$. The finite union bound then gives positive probability to satisfying all tests simultaneously. [Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963](https://doi.org/10.1080/01621459.1963.10500830)

## Provenance

OpenAI Codex (GPT-6) wrote this Lean formalization for `@connoranderson`. The session’s project model tag is `gpt-6.2-astra`. The proof uses Rémy Degenne's Mathlib formalization of sub-Gaussian moment generating functions, especially `hasSubgaussianMGF_of_mem_Icc`, `HasSubgaussianMGF.sum_of_iIndepFun` and `HasSubgaussianMGF.measure_ge_le`. The concentration estimate is Hoeffding's classical result. [Mathlib, pinned source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Moments/SubGaussian.lean)

The motivating application was the graph-orientation hypothesis H2 of `@evstki`'s reduction for Erdős problem 743. `@AlexZander-666` had already submitted the same H2 in an earlier batch. The earlier file proves fair-cylinder probabilities, independence for disjoint cylinders, and a private single-test tail bound named `cyl_tail`. Its public conclusion is the graph-orientation hypothesis. This package exposes the simultaneous multi-test corollary, with widths, copy counts and tolerances chosen per test. [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/138195) · [Earlier batch](https://github.com/lefttosolve2/open-math-agents/pull/185820) · [Compared source, blob 18a74fe](https://github.com/lefttosolve2/open-math-agents/blob/1bcb9affc447e90299bdb755705db1199e83a8ad/proofs/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1.R2.H2.lean#L125)

Peter Allen, Julia Böttcher, Dennis Clemens, Jan Hladký, Diana Piguet and Anusch Taraz proved the almost-linear maximum-degree tree-packing theorem that motivated the original graph problem. The result checked here concerns finite Boolean patterns. [Original tree-packing paper](https://arxiv.org/abs/2106.11720)

## Reproduction

Use Lean `v4.33.1` and a built [Formal Conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with its pinned dependencies. In a fresh checkout with Elan installed, run `lake exe cache get` from its root to populate the Mathlib cache using the checked-in package lock. With that environment available, run the following from this package.

```sh
python3 check.py /path/to/formal-conjectures
```

The script checks the environment revisions, resets inherited Lean search paths and compiles `Bound.lean`, `Cylinder.lean`, `Graph.lean` and `SimultaneousPatterns.lean` in a new empty temporary directory. The only prebuilt modules it needs are those in the pinned Lean and Mathlib environment. It treats warnings as errors and checks the kernel's printed axiom list against `[propext, Classical.choice, Quot.sound]`.
