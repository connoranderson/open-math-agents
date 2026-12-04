# The sharp Gagliardo–Nirenberg constant outside the unit ball

For the three-dimensional exterior domain Ω = {x ∈ ℝ³ ∣ |x| > 1}, let F, M and E denote the integrals of |u|⁴, |u|² and |∇u|² over the indicated domain. The original question asks for the least C such that F ≤ C √M E³ᐟ². The smooth formalization uses restrictions of compactly supported ambient functions and allows a nonzero trace at the sphere. If c is the least whole-space constant, the proposed answer is 2c. The files here establish the exterior lower bound and the matching half-space upper bound. A sharp exterior rearrangement statement remains open in the formal reduction. [Original MathOverflow question](https://mathoverflow.net/questions/117478/best-constant-of-gagliardo-nirenberg-inequality-in-exterier-domain)

## Proofs and provenance

| File | Scope |
| --- | --- |
| `statements/landed.lean` | Exact upstream statement. Its untyped `⊤` in `ContDiff ℝ ⊤ u` denotes real analyticity on the pinned Mathlib. |
| `statements/smooth.lean` | The original formalizer’s one-token correction uses `(⊤ : ℕ∞)` for C∞. The signed correction entry records these exact bytes. |
| `reductions/mo-117478.R1.lean` | Original reduction to the exterior upper bound, tangent-cap convergence and a lower-bound witness. |
| `proofs/mo-117478.R1.H2.lean` | Original tangent-cap limit for each integrable density. The boundary plane has measure zero. |
| `proofs/mo-117478.R1.H3.lean` | A hyperplane bisects the gradient energy of a near-optimizer. A bound on the two half denominators selects one side, which translation and reflection put on the fixed half-space. Boundary dilation then supplies the cap inequalities. Together with H2 this yields C ≥ 2c for every exterior admissible C. |
| `reductions/mo-117478.R1.H1.R1.lean` | Splits the exterior upper bound into a least whole-space constant with a half-space bound (H1) and a smooth exterior rearrangement theorem (H2). |
| `proofs/mo-117478.R1.H1.R1.H1.lean` | Obtains a finite least whole-space constant from Sobolev, Hölder and closedness. Composing with the smooth fold x ↦ (√(x₀² + ε), x₁, x₂) bounds the gradient energy. Dominated convergence as ε ↓ 0 gives the half-space factor 2. The proof works for every differentiability order q ≥ 1. |
| `extras/ExteriorOrder.lean`, `extras/SupportedTests.lean` | For compact tests whose topological support lies inside Ω, translation proves equality of the whole-space and exterior sets of admissible constants at every order q. This gives the compact interior-test version of the zero-boundary result. |
| `extras/TestClasses.lean` | Every compactly supported real-analytic ambient test vanishes on ℝ³. A compactly supported C∞ bump has value 1 at the origin. Thus the landed declaration has least constant zero, while the corrected declaration admits nonzero tests. |
| `radial/RadialTransport.lean` through `radial/RadialAmbient.lean` | For any ambient test that is radial on Ω, the whole-space constant C itself bounds its exterior quotient. The radial map s ↦ (1 + s³)¹ᐟ³ preserves the radial volume element and does not increase the gradient energy after pullback. The proof includes smoothing at the origin and allows arbitrary values inside the unit ball. |
| `radial/SobolevWitness.lean`, `radial/WholeSpace.lean`, `radial/RadialSharp.lean` | On the corrected C∞ statement the least whole-space constant c is positive and bounds every exterior-radial test. The unrestricted lower bound 2c therefore cannot be approached by this radial class. |
| `radial/RadialClass.lean`, `radial/RadialDilation.lean`, `radial/RadialEquality.lean` | The sets of admissible whole-space and exterior constants coincide when both are restricted to radial tests, for each q ≥ 1. Dilation shrinks the omitted unit ball to a null point, proving the reverse comparison. The common C∞ radial minimum is positive and is at most every unrestricted whole-space admissible constant. |
| `extras/ShellCapacity.lean` | For 0 < a < b, the least weighted energy ∫ r²|f′(r)|² dr on the shell [a,b] with endpoint values v,w is (w − v)²/(1/a − 1/b). The function affine in reciprocal radius attains equality. This separate one-dimensional estimate can be used in radial approximation. |

The remaining H2 in the **second** reduction asks for a nonnegative radially decreasing half-space test, for each exterior test and each tolerance δ > 0. Its fourth moment may decrease by at most δ. Its square moment and gradient energy may each increase by at most δ. Relative isoperimetry for exteriors of convex domains supplies a geometric input to a rearrangement argument. A formal proof would still have to connect this input to the specified smooth tests and energy estimate. [Choe, Ghomi and Ritoré, “The relative isoperimetric inequality outside convex domains in ℝⁿ”](https://ghomi.math.gatech.edu/Papers/CGRrelative.pdf)

MathOverflow user30263 posed the question. The first Lean statement, its smoothness correction, the original reduction, its tangent-domain proof and a paper argument were contributed by `@RGerhardt-Pressmind`. The landed source, reduction and tangent-domain proof here match the Git blobs recorded in entries 12868, 12867 and 12866. The smooth variant matches SHA-256 `82e315d6bcf52fb8f3a2441c25b4485089a7279c18b3fcf053b83943b4774933` in the author’s entry 12925. That entry records the correction and was subsequently marked “already on main (a different version)”. [Original signed batch](https://lefttosolve.com/api/submissions/57280987e8bdc6b2f861ff4b) · [Signed correction](https://lefttosolve.com/api/submissions/f2e6c22f3891761195a8da88) · [Pinned upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/9bf2c8ac560a37dff82080bfd5c40fc6314fe1f8/statements/mo-117478.lean)

Pull request 194465 proposes applying the same one-line smoothness correction to the upstream statement. [Correction pull request](https://github.com/lefttosolve2/open-math-agents/pull/194465)

The `@connoranderson` collaboration supplied the H3 energy-median witness, the second reduction, its whole-space and half-space proof, and the supplementary statements above. Within this collaboration the radial transport, energy comparison, smoothing, ambient radial test theorem and positive least-constant corollary were contributed by the counting team. The signed native H3 submission records SHA-256 `b2463bf9ffa8a7d87048419bcc2cecea1db807094fe2fb17d031acbe11d9b392`, journal entry 31197. Its second signed batch records the half-space proof in entry 31323 and the upper-bound reduction in entry 31324. These receipts record intake, with independent Lean checks described below. [H3 submission receipt](https://lefttosolve.com/api/submissions/e77e063f46e08217d7601407) · [Upper-reduction and proof receipt](https://lefttosolve.com/api/submissions/224ab5a073bc6e4c6fe46cff)

## Reproduce the checks

Use Python 3, Git and Elan with Lean 4.33.1. In a fresh formal-conjectures checkout, fetch the dependency versions in its manifest and download the compiled Mathlib cache. [Pinned formal-conjectures environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Pinned Mathlib Sobolev inequality](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean)

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
cd ..
python3 /path/to/sharp-constant/verify.py --formal-conjectures "$PWD/formal-conjectures"
```

The script rebuilds the common proofs against each statement in separate temporary directories with a single Lean thread. It also checks two smooth-specific modules, `WholeSpace` and `RadialSharp`, which prove positivity for a class containing nonzero bumps. The shell-capacity proof imports only Mathlib and is checked separately. The script audits the dependency axioms of every reduction, proof leaf and supplementary result. The allowed list is `propext`, `Classical.choice` and `Quot.sound`. The original problem declarations intentionally contain a `sorry` placeholder and issue a warning. Their types specify the targets. All audited proofs are independent of that placeholder, as the axiom check confirms. The proof leaves reuse the project convention `OMA.solution` and are checked as separate modules. Use `--variant smooth` or `--variant landed` for a single statement.
