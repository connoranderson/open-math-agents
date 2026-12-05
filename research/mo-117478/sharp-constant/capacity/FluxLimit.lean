import CoareaCutoff

open Set MeasureTheory Filter OMA.S_mo_117478
open scoped Topology
namespace ExteriorDistribution

/-- One null set, coming only from differentiability of the variation
distribution, works for every test field in the perimeter supremum. -/
theorem flux_threshold {w : Space → ℝ} (dw : ContDiff ℝ 1 w) (cw : HasCompactSupport w)
    {t : ℝ} (tp : 0≤t) {A : ℝ → ℝ} (dA : DifferentiableAt ℝ A t)
    (bands : ∀ d : ℝ, 0<d → (∫ x in {y | t<w y ∧ w y≤t+d}, ‖fderiv ℝ w x‖ ∂μ) = A (t+d)-A t)
    {J : Space → ℝ} (ji : Integrable J μ)
    (parts : ∀ U : Space → ℝ, ContDiff ℝ 1 U → HasCompactSupport U →
      (∫ x, U x * J x ∂μ) ≤ ∫ x, ‖fderiv ℝ U x‖ ∂μ) :
    (∫ x in {y | t<w y}, J x ∂μ) ≤ deriv A t := by
  classical
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let K (n : ℕ) : ℝ := 1+d n
  have dp (n) : 0<d n := by dsimp [d]; positivity
  have kp (n) : 1<K n := lt_add_of_pos_right _ (dp n)
  choose U du cu limits low high grad using fun n => coarea_cutoff dw cw tp (dp n) (kp n)
  let s := {y : Space | t<w y}
  have sm : MeasurableSet s := measurableSet_lt measurable_const dw.continuous.measurable
  have dz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have one : Tendsto K atTop (𝓝 1) := by simpa only [add_zero] using (tendsto_const_nhds (x:=1)).add dz
  have member : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨dz,.of_forall dp⟩
  have core := dA.hasDerivAt.tendsto_slope_zero_right.comp member
  have derivative : Tendsto (fun n => (K n / d n)*(A (t+d n)-A t)) atTop (𝓝 (deriv A t)) := by
    simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_assoc,one_mul] using one.mul core
  have converge : Tendsto (fun n => ∫ x,U n x*J x ∂μ) atTop (𝓝 (∫ x in s,J x ∂μ)) := by
    rw [← integral_indicator sm]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖J x‖)
    · exact fun n => ((du n).continuous.aestronglyMeasurable).mul ji.aestronglyMeasurable
    · exact ji.norm
    · intro n
      apply ae_of_all
      intro x
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (limits n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (limits n x).2
    · apply ae_of_all
      intro x
      by_cases gt : t < w x
      · rw [indicator_of_mem (show x∈s from gt)]
        apply tendsto_congr' _ |>.mpr tendsto_const_nhds
        filter_upwards [dz.eventually (gt_mem_nhds (sub_pos.mpr gt))] with n hn
        rw [high n x (by linarith),one_mul]
      · rw [indicator_of_notMem (show x∉s from gt)]
        simpa only [low _ x (not_lt.mp gt),zero_mul] using
          (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  apply le_of_tendsto_of_tendsto' converge derivative
  intro n
  apply (parts (U n) (du n) (cu n)).trans
  have gu : Integrable (fun x => ‖fderiv ℝ (U n) x‖) μ :=
    (((du n).continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (μ:=volume) ((cu n).fderiv ℝ).norm).integrableOn
  have gw : Integrable (fun x => ‖fderiv ℝ w x‖) μ :=
    ((dw.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (μ:=volume) (cw.fderiv ℝ).norm).integrableOn
  have bandM : MeasurableSet {y : Space | t<w y ∧ w y≤t+d n} := (measurableSet_lt (measurable_const (a:=t)) dw.continuous.measurable).inter
    (measurableSet_le dw.continuous.measurable (measurable_const (a:=t+d n)))
  have cmp := integral_mono gu ((gw.indicator bandM).const_mul (K n / d n)) (grad n)
  rwa [integral_const_mul,integral_indicator bandM,bands _ (dp _)] at cmp
end ExteriorDistribution
#print axioms ExteriorDistribution.flux_threshold
