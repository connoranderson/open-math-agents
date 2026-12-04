import OMAStatements.S_mo_117478

/-! The radial volume transport from all of three-space to the exterior unit ball. -/
namespace ExteriorRadial
open Set MeasureTheory OMA.S_mo_117478
open scoped Topology

noncomputable def radius (s : ℝ) : ℝ := (1+s^3)^(1/3 : ℝ)
noncomputable def jac (s : ℝ) : ℝ := s^2/(radius s)^2

lemma radius_pos {s : ℝ} (hs : 0 ≤ s) : 0 < radius s :=
  Real.rpow_pos_of_pos (by positivity) _

lemma radius_cube {s : ℝ} (hs : 0 ≤ s) : radius s ^ 3 = 1+s^3 := by
  unfold radius
  rw [← Real.rpow_mul_natCast (by positivity) _ 3]
  norm_num

lemma radius_le {s : ℝ} (hs : 0 ≤ s) : s ≤ radius s := by
  apply (pow_le_pow_iff_left₀ hs (radius_pos hs).le (by decide : 3 ≠ 0)).mp
  rw [radius_cube hs]
  linarith

lemma jac_bounds {s : ℝ} (hs : 0 ≤ s) : 0 ≤ jac s ∧ jac s ≤ 1 := by
  refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  exact (div_le_one (sq_pos_of_pos (radius_pos hs))).mpr (pow_le_pow_left₀ hs (radius_le hs) 2)

lemma radius_deriv {s : ℝ} (hs : 0 ≤ s) : HasDerivAt radius (jac s) s := by
  have hbase : 0 < 1+s^3 := by positivity
  have hd : HasDerivAt (fun t : ℝ => 1+t^3) (3*s^2) s := by simpa using ((hasDerivAt_id s).pow 3).const_add 1
  have h := hd.rpow_const (p := (1/3 : ℝ)) (Or.inl hbase.ne')
  change HasDerivAt radius (3*s^2*(1/3)*(1+s^3)^(1/3-1 : ℝ)) s at h
  have hex : (1/3-1:ℝ) = -(1/3*(2:ℕ)) := by norm_num
  rw [hex, Real.rpow_neg hbase.le, Real.rpow_mul_natCast hbase.le] at h
  convert h using 1
  unfold jac radius
  ring

lemma radius_image : radius '' Ioi 0 = Ioi 1 := by
  ext r
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hs' : 0 < s := hs
    apply (pow_lt_pow_iff_left₀ zero_le_one (radius_pos hs'.le).le (by decide : 3≠0)).mp
    rw [radius_cube hs'.le,one_pow]
    linarith [pow_pos hs' 3]
  · intro hr
    have hr' : 1 < r := hr
    have hc : 0 < r^3-1 := by nlinarith [pow_lt_pow_left₀ hr' zero_le_one (by decide : 3≠0)]
    let s := (r^3-1)^(1/3:ℝ)
    have hs : 0 < s := Real.rpow_pos_of_pos hc _
    have hcube : s^3 = r^3-1 := by
      unfold s
      rw [← Real.rpow_mul_natCast hc.le _ 3]
      norm_num
    refine ⟨s,hs,(show Odd 3 by decide).pow_injective ?_⟩
    change radius s ^ 3 = r^3
    rw [radius_cube hs.le,hcube]
    ring

lemma radius_inj : InjOn radius (Ioi 0) := by
  intro s hs t ht h
  apply (show Odd 3 by decide).pow_injective
  have := congrArg (·^3) h
  simpa only [radius_cube (le_of_lt hs), radius_cube (le_of_lt ht), add_right_inj] using this

/-- The change of variables preserves the radial measure r² dr. -/
theorem integral_profile (g : ℝ → ℝ) :
    (∫ s in Ioi 0, s^2 * g (radius s)) = ∫ r in Ioi 1, r^2 * g r := by
  rw [← radius_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s hs => (radius_deriv (le_of_lt hs)).hasDerivWithinAt) radius_inj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change s^2*g (radius s) = |jac s| • (radius s ^ 2 * g (radius s))
  rw [abs_of_nonneg (jac_bounds (le_of_lt hs)).1,smul_eq_mul,jac]
  field_simp [(radius_pos (le_of_lt hs)).ne']

/-- Polar integration with the dimension and angular factor exposed. -/
private theorem polar (g : ℝ → ℝ) :
    (∫ x : Space, g ‖x‖) = (3*volume.real (Metric.ball (0:Space) 1)) *
      ∫ r in Ioi 0, r^2 * g r := by
  rw [integral_fun_norm_addHaar volume g]
  simp [Space, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem polar_exterior (g : ℝ → ℝ) :
    (∫ x in exterior, g ‖x‖) = (3*volume.real (Metric.ball (0:Space) 1)) *
      ∫ r in Ioi 1, r^2 * g r := by
  have hmeas : MeasurableSet exterior := measurableSet_lt measurable_const continuous_norm.measurable
  rw [← integral_indicator hmeas]
  change (∫ x : Space, (exterior.indicator (fun y : Space => g ‖y‖)) x) = _
  have hfun (x : Space) : exterior.indicator (fun y : Space => g ‖y‖) x = (Ioi 1).indicator g ‖x‖ := by
    by_cases h : 1 < ‖x‖ <;> simp [indicator,exterior,h]
  simp_rw [hfun]
  rw [polar]
  congr 1
  have heq (r : ℝ) : r^2*(Ioi 1).indicator g r = (Ioi 1).indicator (fun t => t^2*g t) r := by
    by_cases h : 1 < r <;> simp [indicator,h]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]

/-- The distributions of every radial integrand agree after pulling it to all of space. -/
theorem integral_transport (g : ℝ → ℝ) :
    (∫ x : Space, g (radius ‖x‖)) = ∫ x in exterior, g ‖x‖ := by
  rw [polar_exterior]
  exact (polar (fun s => g (radius s))).trans (congrArg _ (integral_profile g))

end ExteriorRadial
#print axioms ExteriorRadial.integral_transport
