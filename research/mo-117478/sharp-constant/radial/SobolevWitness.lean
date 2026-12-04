import OMAStatements.S_mo_117478

/-! Existence of the sharp whole-space constant in dimension three. -/
namespace ExteriorWholeSpace
open MeasureTheory OMA.S_mo_117478
open scoped ENNReal NNReal

noncomputable def sobolevConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2

/-- The homogeneous Sobolev estimate with the project’s choice of derivative norm. -/
lemma sobolev {u : Space → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    lpNorm u 6 volume ≤ (sobolevConstant : ℝ) * lpNorm (fderiv ℝ u) 2 volume := by
  have hd := hu.continuous_fderiv (by norm_num)
  have hdLp : MemLp (fderiv ℝ u) 2 volume := hd.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure Space))
    hu hc (p := 2) (p' := 6) (by norm_num) (by simp [Space]) (by norm_num [Space])
  change eLpNorm u 6 volume ≤ ↑sobolevConstant * eLpNorm (fderiv ℝ u) 2 volume at h
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hdLp.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm hu.continuous.aestronglyMeasurable,
    toReal_eLpNorm hd.aestronglyMeasurable] using hs

private lemma interpolate {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    (∫ x, (u x)^4) ≤ Real.sqrt (∫ x, (u x)^2) * Real.sqrt (∫ x, (u x)^6) := by
  have hc3 : HasCompactSupport (fun x => (u x)^3) :=
    hc.comp_left (g := fun t : ℝ => t^3) (by norm_num)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (hu.memLp_of_hasCompactSupport hc) ((hu.pow 3).memLp_of_hasCompactSupport hc3)
  have h4 (x : Space) : ‖u x‖ * ‖(u x)^3‖ = (u x)^4 := by
    rw [norm_pow, ← pow_succ', Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  have h2 (x : Space) : ‖u x‖ ^ (2 : ℝ) = (u x)^2 := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h6 (x : Space) : ‖(u x)^3‖ ^ (2 : ℝ) = (u x)^6 := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul]
  simpa only [Pi.pow_apply, h4, h2, h6, ← Real.sqrt_eq_rpow] using h

/-- One uniform bound for all compactly supported continuously differentiable tests. -/
theorem compact_bound {u : Space → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ x, (u x)^4) ≤ (sobolevConstant : ℝ)^3 *
      den (∫ x, (u x)^2) (∫ x, ‖fderiv ℝ u x‖^2) := by
  have hd := hu.continuous_fderiv (by norm_num)
  have h2 : lpNorm (fderiv ℝ u) 2 volume = Real.sqrt (∫ x, ‖fderiv ℝ u x‖^2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hd.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [one_div]
  have h6 : (lpNorm u 6 volume)^3 = Real.sqrt (∫ x, (u x)^6) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hu.continuous.aestronglyMeasurable, Real.sqrt_eq_rpow]
    have h6' (x : Space) : ‖u x‖^(6 : ℝ) = (u x)^6 := by
      rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        Even.pow_abs (by decide : Even 6)]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [h6']
    rw [← Real.rpow_mul_natCast (integral_nonneg (fun x => by positivity)) _ 3]
    norm_num
  have hcub := pow_le_pow_left₀ lpNorm_nonneg (sobolev hu hc) 3
  rw [h6, mul_pow, h2] at hcub
  calc
    _ ≤ _ := interpolate hu.continuous hc
    _ ≤ Real.sqrt (∫ x, (u x)^2) * ((sobolevConstant : ℝ)^3 *
        (Real.sqrt (∫ x, ‖fderiv ℝ u x‖^2))^3) := by
      exact mul_le_mul_of_nonneg_left hcub (Real.sqrt_nonneg _)
    _ = _ := by unfold den; ring

end ExteriorWholeSpace
#print axioms ExteriorWholeSpace.compact_bound
