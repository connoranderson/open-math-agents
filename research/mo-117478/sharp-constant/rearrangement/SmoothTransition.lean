import Mathlib

open Set MeasureTheory
open scoped Interval
namespace ExteriorSmoothTransition

/-- A smooth unit step whose Lipschitz bound can be made arbitrarily close to
the optimal bound one. This gives smooth radial nearly minimizing condensers. -/
theorem exists_step {K : ℝ} (hK : 1 < K) :
    ∃ S : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) S ∧ Monotone S ∧
      (∀ t ≤ 0, S t = 0) ∧ (∀ t ≥ 1, S t = 1) ∧
      (∀ t, 0 ≤ deriv S t ∧ deriv S t ≤ K) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  let b : ContDiffBump (1/2 : ℝ) :=
    ⟨1/(2*K),1/2,by positivity,by apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr; linarith⟩
  let g := b.normed volume
  let S : ℝ → ℝ := fun t => ∫ x in 0..t, g x
  have dg (t : ℝ) : HasDerivAt S (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (b.continuous_normed.intervalIntegrable 0 t)
      b.continuous_normed.aestronglyMeasurable.stronglyMeasurableAtFilter b.continuous_normed.continuousAt
  have d : deriv S = g := funext fun t => (dg t).deriv
  have smooth : ContDiff ℝ (⊤ : ℕ∞) S := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (dg t).differentiableAt, d ▸ b.contDiff_normed⟩
  have supp : Function.support g ⊆ Ioo 0 1 := by
    rw [show Function.support g = Metric.ball (1/2) b.rOut from b.support_normed_eq]
    intro t ht
    rw [Real.ball_eq_Ioo] at ht
    norm_num [b] at ht
    exact ht
  have mono := monotone_of_deriv_nonneg (fun t => (dg t).differentiableAt)
    (fun t => d ▸ b.nonneg_normed t)
  refine ⟨S,smooth,mono,?_,?_,?_⟩
  · intro t ht
    change (∫ x in 0..t, g x) = 0
    rw [intervalIntegral.integral_symm]
    suffices H : (∫ x in t..0, g x) = 0 by simp [H]
    calc
      _ = ∫ x in t..0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro x hx
        exact Function.notMem_support.mp fun hm => (not_lt_of_ge hx.2) (supp hm).1
      _ = _ := by simp
  · intro t ht
    change (∫ x in 0..t, g x) = 1
    rw [intervalIntegral.integral_of_le (zero_le_one.trans ht),
      setIntegral_eq_integral_of_forall_compl_eq_zero, b.integral_normed]
    intro x hx
    exact Function.notMem_support.mp fun h => hx ⟨(supp h).1,(supp h).2.le.trans ht⟩
  · intro t
    rw [d]
    refine ⟨b.nonneg_normed t, (b.normed_le_div_measure_closedBall_rIn (μ:=volume) t).trans ?_⟩
    rw [Real.volume_real_closedBall b.rIn_pos.le]
    dsimp [b]
    field_simp [hK0.ne']
    exact le_rfl
end ExteriorSmoothTransition
#print axioms ExteriorSmoothTransition.exists_step
