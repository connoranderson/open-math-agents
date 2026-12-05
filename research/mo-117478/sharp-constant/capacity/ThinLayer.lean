import LayerRamp

open Set MeasureTheory OMA.S_mo_117478 ExteriorLevelMoments
open scoped ENNReal
namespace ExteriorDistribution

private theorem measurable_band {u : Space → ℝ} (du : Continuous u) (l h : ℝ) :
    MeasurableSet (band u l h) :=
  (measurableSet_lt measurable_const du.abs.measurable).inter
    (measurableSet_le du.abs.measurable measurable_const)

private theorem grad_integrable {u : Space → ℝ} (du : ContDiff ℝ 1 u) (cu : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖) μ :=
  ((du.continuous_fderiv (by norm_num)).norm.integrable_of_hasCompactSupport
    (μ := volume) (cu.fderiv ℝ).norm).integrableOn

/-- Integration of the pointwise ramp bound over the exterior. -/
theorem exists_integral_layer_ramp {u : Space → ℝ} (du : ContDiff ℝ 1 u) (cu : HasCompactSupport u)
    {l h K : ℝ} (hl : 0 ≤ l) (lh : l < h) (hK : 1 < K) :
    ∃ w : Space → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, h ≤ |u x| → w x = 1) ∧
      (∫ x in exterior, ‖fderiv ℝ w x‖) ≤
        (K/(h-l)) * ∫ x in band u l h, ‖fderiv ℝ u x‖ ∂μ := by
  obtain ⟨w,dw,cw,w0,w1,grad⟩ := exists_layer_ramp du cu hl lh hK
  refine ⟨w,dw,cw,w0,w1,?_⟩
  have mb := measurable_band du.continuous l h
  have mi := ((grad_integrable du cu).indicator mb).const_mul (K/(h-l))
  have cmp := integral_mono (grad_integrable dw cw) mi grad
  rwa [integral_const_mul, integral_indicator mb] at cmp

private theorem super_finite {u : Space → ℝ} (cu : HasCompactSupport u) {l : ℝ} (hl : 0 ≤ l) :
    μ (super (fun x => |u x|) l) ≠ ∞ := by
  apply measure_ne_top_of_subset (s := tsupport u) _ ((Measure.restrict_le_self (μ := volume) (s := exterior) (tsupport u)).trans_lt cu.measure_lt_top).ne
  intro x hx
  exact subset_tsupport u (by
    change u x ≠ 0
    intro z
    change l < |u x| at hx
    simp [z] at hx
    linarith)

private theorem measure_band {u : Space → ℝ} (du : Continuous u) (cu : HasCompactSupport u)
    {l h : ℝ} (hl : 0 ≤ l) (lh : l < h) :
    μ.real (band u l h) = mass u l - mass u h := by
  have eqs : band u l h = super (fun x => |u x|) l \ super (fun x => |u x|) h := by
    ext x
    simp [band,super]
  unfold mass
  rw [max_eq_right hl,max_eq_right (hl.trans lh.le),eqs]
  exact measureReal_sdiff (fun x hx => lh.trans hx) (measurableSet_lt measurable_const du.abs.measurable)
      (super_finite cu hl)

private theorem energy_band {u : Space → ℝ} (du : ContDiff ℝ 1 u) (cu : HasCompactSupport u)
    {l h : ℝ} (lh : l < h) :
    (∫ x in band u l h, ‖fderiv ℝ u x‖^2 ∂μ) = energy u h - energy u l := by
  have eqs : band u l h = {x | |u x| ≤ h} \ {x | |u x| ≤ l} := by
    ext x
    simp [band,and_comm]
  have hi : Integrable (fun x => ‖fderiv ℝ u x‖^2) μ :=
    (ExteriorOrder.test_integrable le_rfl u du cu).2.2.integrableOn
  rw [eqs]
  exact setIntegral_sdiff (measurableSet_le du.continuous.abs.measurable measurable_const)
    hi.integrableOn (fun x hx => hx.trans lh.le)

private theorem sum_sq {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (g : X → ℝ) (pos : ∀ x, 0 ≤ g x) (meas : AEStronglyMeasurable g ν)
    (sq : Integrable (fun x => (g x)^2) ν) :
    (∫ x, g x ∂ν)^2 ≤ (∫ x, (g x)^2 ∂ν) * ν.real univ := by
  have m2 := (memLp_two_iff_integrable_sq meas).mpr sq
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := g) (g := fun _ => (1:ℝ))
    Real.HolderConjugate.two_two (.of_forall pos) (.of_forall fun _ => zero_le_one)
    (by norm_num; exact m2) (memLp_const 1)
  simp only [mul_one,Real.rpow_two,← Real.sqrt_eq_rpow,integral_const,
    smul_eq_mul] at H
  have non : 0 ≤ ∫ x, g x ∂ν := integral_nonneg fun x => pos x
  have non2 : 0 ≤ ∫ x, (g x)^2 ∂ν := integral_nonneg fun x => sq_nonneg (g x)
  have bound := pow_le_pow_left₀ non H 2
  simpa [mul_pow, Real.sq_sqrt non2, Real.sq_sqrt measureReal_nonneg] using bound

/-- Smooth capped tests, Hölder's inequality, and the limit K ↓ 1 give the sharp finite-layer inequality. -/
theorem layerCapacity_of_cutBound {u : Space → ℝ} (du : ContDiff ℝ 1 u) (cu : HasCompactSupport u)
    (cut : CutBound u) : LayerCapacity u := by
  intro l h hl lh _
  let J := ∫ x in band u l h, ‖fderiv ℝ u x‖ ∂μ
  let C := 2*Real.pi*(radius u h)^2
  have J0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have dp : 0 < h-l := sub_pos.mpr lh
  have bound (K : ℝ) (hK : 1 < K) : C * (h-l) ≤ K * J := by
    obtain ⟨w,dw,cw,w0,w1,grad⟩ := exists_integral_layer_ramp du cu hl lh hK
    have hw := cut h (hl.trans lh.le) w dw cw w0 (fun x _ hx => (w1 x hx.le).ge)
    have H : C ≤ (K/(h-l))*J := hw.trans grad
    apply (le_div_iff₀ dp).mp
    simpa only [div_mul_eq_mul_div] using H
  have sharp : C * (h-l) ≤ J := by
    by_contra! bad
    let e := (C*(h-l)-J)/(J+1)
    have ep : 0 < e := div_pos (sub_pos.mpr bad) (by linarith)
    have ident : e*(J+1) = C*(h-l)-J := div_mul_cancel₀ _ (by linarith)
    have := bound (1+e) (by linarith)
    nlinarith
  have bandfin : μ (band u l h) ≠ ∞ :=
    measure_ne_top_of_subset (fun x hx => (show x ∈ band u l h from hx).1) (super_finite cu hl)
  let : IsFiniteMeasure (μ.restrict (band u l h)) := ⟨by simpa using bandfin.lt_top⟩
  have gi := grad_integrable du cu
  have gi2 : Integrable (fun x => ‖fderiv ℝ u x‖^2) μ :=
    (ExteriorOrder.test_integrable le_rfl u du cu).2.2.integrableOn
  have CS := sum_sq (μ.restrict (band u l h)) (fun x => ‖fderiv ℝ u x‖) (fun x => norm_nonneg _)
    gi.integrableOn.aestronglyMeasurable gi2.integrableOn
  have me : (μ.restrict (band u l h)).real univ = μ.real (band u l h) := by simp [Measure.real]
  rw [me,measure_band du.continuous cu hl lh,energy_band du cu lh] at CS
  calc
    _ = (C*(h-l))^2 := by simp [C,mul_pow]
    _ ≤ J^2 := pow_le_pow_left₀ (mul_nonneg C0 dp.le) sharp _
    _ ≤ _ := CS

end ExteriorDistribution
#print axioms ExteriorDistribution.exists_integral_layer_ramp
#print axioms ExteriorDistribution.layerCapacity_of_cutBound
