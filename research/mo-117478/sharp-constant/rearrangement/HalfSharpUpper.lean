import FoldMoments

open MeasureTheory Filter OMA.S_mo_117478 ExteriorOrder
open scoped Topology

namespace ExteriorSmoothFold

private theorem moment_support {f : Space → ℝ} (hc : HasCompactSupport f)
    (k : ℕ) (hk : k≠0) : HasCompactSupport (fun x => (f x)^k) :=
  hc.comp_left (g:=fun z : ℝ => z^k) (zero_pow hk)

lemma den_double (M E : ℝ) : den (2*M) (2*E)=4*den M E := by
  unfold den
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  calc _ = (Real.sqrt 2)^2*(Real.sqrt 2)^2*(Real.sqrt M*(Real.sqrt E)^3) := by ring
       _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring

/-- A whole-space constant gives twice that constant on the half-space, at every order at least one. -/
theorem half_upper {q : WithTop ℕ∞} (hq : 1≤q) {c : ℝ} (hc : c∈admissibleAt q Set.univ) :
    2*c∈admissibleAt q half := by
  refine ⟨mul_nonneg (by norm_num) hc.1,?_⟩
  intro u hu compact
  let F := fun x => (u x)^4
  let M := fun x => (u x)^2
  let E := fun x => ‖fderiv ℝ u x‖^2
  have dcont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))
  have cF : Continuous F := hu.continuous.pow 4
  have cM : Continuous M := hu.continuous.pow 2
  have cE : Continuous E := dcont.norm.pow 2
  have kF : HasCompactSupport F := moment_support compact 4 (by decide)
  have kM : HasCompactSupport M := moment_support compact 2 (by decide)
  have kE : HasCompactSupport E := moment_support (compact.fderiv ℝ).norm 2 (by decide)
  have bound (n : ℕ) : (∫ x, F (fold (epsilon n) x)) ≤
      c*den (∫ x, M (fold (epsilon n) x)) (∫ x, E (fold (epsilon n) x)) := by
    let v := u ∘ fold (epsilon n)
    have hv : ContDiff ℝ q v := hu.comp (fold_contDiff (epsilon_pos n))
    have kv : HasCompactSupport v := compact_fold compact (epsilon_pos n).le
    have b := hc.2 v hv kv
    simp only [Measure.restrict_univ] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ hc.1
    unfold den
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    apply integral_mono (test_integrable hq v hv kv).2.2
      (folded_integrable E cE kE (epsilon_pos n).le)
    intro x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (energy_le hq (epsilon_pos n) u hu x)
  have limF := integral_fold_limit F cF kF
  have limM := integral_fold_limit M cM kM
  have limE := integral_fold_limit E cE kE
  have final := le_of_tendsto_of_tendsto' limF (tendsto_const_nhds.mul (limM.sqrt.mul (limE.sqrt.pow 3))) bound
  change 2*(∫ x in half, F x) ≤ c*den (2*(∫ x in half, M x)) (2*(∫ x in half, E x)) at final
  rw [den_double] at final
  change (∫ x in half, F x) ≤ (2*c)*den (∫ x in half, M x) (∫ x in half,E x)
  linarith

end ExteriorSmoothFold
#print axioms ExteriorSmoothFold.half_upper
