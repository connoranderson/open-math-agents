import RadialClass
import ExteriorCapOrder

namespace ExteriorRadial
open Set Filter MeasureTheory OMA.S_mo_117478 ExteriorOrder
open scoped Topology

private def outside (a : ℝ) : Set Space := {x | a < ‖x‖}
private lemma outside_meas (a : ℝ) : MeasurableSet (outside a) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

private lemma scaled_iff {a : ℝ} (ha : 0 < a) (x : Space) : x ∈ exterior ↔ a • x ∈ outside a := by
  change 1 < ‖x‖ ↔ a < ‖a • x‖
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  constructor
  · intro h
    nlinarith [mul_pos ha (sub_pos.mpr h)]
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hn)]

private theorem integral_scaled {a : ℝ} (ha : 0 < a) (f : Space → ℝ) :
    (∫ x in exterior, f (a • x)) = (a⁻¹)^3 * ∫ y in outside a, f y := by
  classical
  have hm : MeasurableSet exterior := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integral_indicator hm,← integral_indicator (outside_meas a)]
  have ind (x : Space) : exterior.indicator (fun z => f (a • z)) x = (outside a).indicator f (a • x) := by
    by_cases h : x∈exterior
    · rw [indicator_of_mem h,indicator_of_mem ((scaled_iff ha x).mp h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (fun z => h ((scaled_iff ha x).mpr z))]
  simp_rw [ind]
  simpa [Space,smul_eq_mul,inv_pow] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure Space) ((outside a).indicator f) a (hR := ha.le)

private lemma derivative_scaled {u : Space → ℝ} (hu : Differentiable ℝ u) {a : ℝ}
    (ha : 0 < a) (x : Space) :
    ‖fderiv ℝ (fun y : Space => u (a • y)) x‖ = a * ‖fderiv ℝ u (a • x)‖ := by
  have lin : HasFDerivAt (fun z : Space => a • z) (a • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul a
  have der := (hu (a • x)).hasFDerivAt.comp x lin
  change ‖fderiv ℝ (u ∘ (fun z : Space => a • z)) x‖ = _
  rw [der.fderiv,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,norm_smul,Real.norm_of_nonneg ha.le]

private theorem outside_bound {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ radialAdmissibleAt q exterior) {u : Space → ℝ} (hu : ContDiff ℝ q u)
    (hc : HasCompactSupport u) (hr : radialOn univ u) {a : ℝ} (ha : 0 < a) :
    (∫ x in outside a, (u x)^4) ≤ C * den (∫ x in outside a, (u x)^2)
      (∫ x in outside a, ‖fderiv ℝ u x‖^2) := by
  let v := fun x : Space => u (a • x)
  have hv : ContDiff ℝ q v := hu.comp (by fun_prop : ContDiff ℝ q (fun x : Space => a • x))
  have hr' : radialOn exterior v := fun x _ y _ h => hr (a • x) (mem_univ _) (a • y) (mem_univ _)
    (by simp [norm_smul,h])
  have h := hC.2 v hv (hc.comp_smul ha.ne') hr'
  have h4 : (∫ x in exterior, (v x)^4) = (a⁻¹)^3 * ∫ y in outside a, (u y)^4 :=
    integral_scaled ha (fun y => (u y)^4)
  have h2 : (∫ x in exterior, (v x)^2) = (a⁻¹)^3 * ∫ y in outside a, (u y)^2 :=
    integral_scaled ha (fun y => (u y)^2)
  have he : (∫ x in exterior, ‖fderiv ℝ v x‖^2) = a⁻¹ * ∫ y in outside a, ‖fderiv ℝ u y‖^2 := by
    change (∫ x in exterior, ‖fderiv ℝ (fun y : Space => u (a • y)) x‖^2) = _
    simp_rw [derivative_scaled ((hu.of_le hq).differentiable one_ne_zero) ha,mul_pow]
    rw [integral_const_mul,integral_scaled ha (fun y => ‖fderiv ℝ u y‖^2),← mul_assoc]
    congr 1
    field_simp [ha.ne']
  rw [h4,h2,he,den_scale (inv_nonneg.mpr ha.le),← mul_left_comm] at h
  exact (le_of_mul_le_mul_left h (pow_pos (inv_pos.mpr ha) 3))

private theorem limit_outside {f : Space → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x in outside (1 / ((n:ℝ)+1)), f x) atTop (𝓝 (∫ x, f x)) := by
  let s (n : ℕ) := outside (1/((n:ℝ)+1))
  have mono : Monotone s := by
    intro i j hij x hx
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1) (by linarith)) hx
  have union : (⋃ n, s n) = ({0}ᶜ : Set Space) := by
    ext x
    simp only [mem_iUnion,mem_compl_iff,mem_singleton_iff]
    constructor
    · rintro ⟨n,hn⟩ rfl
      have : 1/((n:ℝ)+1) < ‖(0:Space)‖ := hn
      rw [norm_zero] at this
      exact (not_lt_of_ge (by positivity : 0 ≤ 1/((n:ℝ)+1))) this
    · intro hx
      have hh : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < ‖x‖ :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (norm_pos_iff.mpr hx)
      exact hh.exists
  have ht := tendsto_setIntegral_of_monotone (f := f) (fun n => outside_meas _) mono hf.integrableOn
  rw [union,restrict_compl_singleton] at ht
  exact ht

/-- Dilation sends the missing unit ball to a vanishing ball. It transfers every
valid exterior radial constant to every whole-space radial test. -/
theorem exterior_radial_subset_whole {q : WithTop ℕ∞} (hq : 1 ≤ q) :
    radialAdmissibleAt q exterior ⊆ radialAdmissibleAt q Set.univ := by
  intro C hC
  refine ⟨hC.1,fun u hu hc hr => ?_⟩
  obtain ⟨i4,i2,ie⟩ := test_integrable hq u hu hc
  simp only [Measure.restrict_univ]
  exact le_of_tendsto_of_tendsto' (limit_outside i4) (tendsto_const_nhds.mul
    ((Real.continuous_sqrt.continuousAt.tendsto.comp (limit_outside i2)).mul
      ((Real.continuous_sqrt.continuousAt.tendsto.comp (limit_outside ie)).pow 3)))
    (fun n => outside_bound hq hC hu hc hr (by positivity : 0 < 1/((n:ℝ)+1)))

end ExteriorRadial
#print axioms ExteriorRadial.exterior_radial_subset_whole
