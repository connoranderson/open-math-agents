import ExteriorOrder

/-! Dilating at a point of the unit sphere transfers the exterior inequality to its tangent caps. -/
namespace ExteriorOrder
open MeasureTheory OMA.S_mo_117478
open scoped ENNReal

noncomputable def pole : Space := EuclideanSpace.single 0 1
noncomputable def scale (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable def pull (n : ℕ) (x : Space) : Space := scale n • (x-pole)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma cap_iff (n : ℕ) (y : Space) : pole+(scale n)⁻¹ • y ∈ exterior ↔ y∈cap n := by
  let a := (scale n)⁻¹
  have ha : 0<a := inv_pos.mpr (scale_pos n)
  have e := norm_add_sq_real pole (a • y)
  have unit : ‖pole‖=1 := by simp [pole]
  have inner : inner ℝ pole (a • y)=a*y 0 := by
    rw [real_inner_smul_right]
    simp [pole,EuclideanSpace.inner_single_left]
  rw [unit,inner,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at e
  change 1 < ‖pole+a • y‖ ↔ 0 < 2*y 0 + (1/((n:ℝ)+1))*‖y‖^2
  rw [one_div]
  change 1 < ‖pole+a • y‖ ↔ 0 < 2*y 0 + a*‖y‖^2
  have norm0 := norm_nonneg (pole+a • y)
  constructor
  · intro h
    have hsq : 1 < ‖pole+a • y‖^2 := by nlinarith [sq_nonneg (‖pole+a • y‖-1)]
    apply (mul_pos_iff_of_pos_left ha).mp
    nlinarith
  · intro h
    have pos := mul_pos ha h
    by_contra! no
    nlinarith [mul_nonneg (by linarith : 0≤1-‖pole+a • y‖) (by linarith : 0≤1+‖pole+a • y‖)]

lemma exterior_iff (n : ℕ) (x : Space) : x∈exterior ↔ pull n x∈cap n := by
  have e := cap_iff n (pull n x)
  simpa [pull,smul_smul,(scale_pos n).ne',add_comm] using e

lemma measurable_cap (n : ℕ) : MeasurableSet (cap n) := by
  apply (isOpen_lt (f:=fun _:Space=> (0:ℝ)) continuous_const _).measurableSet
  fun_prop

theorem integral_pull (n : ℕ) (f : Space→ℝ) :
    (∫ x in exterior, f (pull n x)) = ((scale n)⁻¹)^3 * ∫ y in cap n, f y := by
  classical
  have extM : MeasurableSet exterior := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [←integral_indicator extM,←integral_indicator (measurable_cap n)]
  have ind (x : Space) :
      exterior.indicator (fun z=>f (pull n z)) x=(cap n).indicator f (pull n x) := by
    by_cases h : x∈exterior
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((exterior_iff n x).mp h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun z=>h ((exterior_iff n x).mpr z))]
  simp_rw [ind]
  unfold pull
  rw [integral_sub_right_eq_self (fun z : Space=>(cap n).indicator f (scale n • z)) pole]
  simpa [Space,smul_eq_mul,inv_pow] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure Space) ((cap n).indicator f) (scale n)
      (hR:=(scale_pos n).le)

lemma pull_fderiv_norm {q : WithTop ℕ∞} (hq : 1 ≤ q) (n : ℕ) (u : Space→ℝ) (hu : ContDiff ℝ q u) (x : Space) :
    ‖fderiv ℝ (fun z=>u (pull n z)) x‖=scale n*‖fderiv ℝ u (pull n x)‖ := by
  have lin : HasFDerivAt (pull n) (scale n • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).sub_const pole).const_smul (scale n)
  have der := ((hu.differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))).differentiableAt (x:=pull n x)).hasFDerivAt.comp x lin
  change ‖fderiv ℝ (u ∘ pull n) x‖=_
  rw [der.fderiv,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,norm_smul,
    Real.norm_eq_abs,abs_of_pos (scale_pos n)]

lemma den_scale {a : ℝ} (ha : 0≤a) (M E : ℝ) :
    den (a^3*M) (a*E)=a^3*den M E := by
  have root : Real.sqrt (a^3)=a*Real.sqrt a := by
    rw [show a^3=a^2*a by ring,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  unfold den
  rw [Real.sqrt_mul (pow_nonneg ha 3),Real.sqrt_mul ha,root]
  calc _ = (a*(Real.sqrt a)^2*(Real.sqrt a)^2) * (Real.sqrt M*(Real.sqrt E)^3) := by ring
       _ = _ := by rw [Real.sq_sqrt ha]; ring

/-- Every admissible exterior constant controls the restriction to every rescaled tangent cap. -/
theorem cap_bound {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ} (hc : C∈admissibleAt q exterior) (n : ℕ) (u : Space→ℝ)
    (hu : ContDiff ℝ q u) (compact : HasCompactSupport u) :
    (∫ y in cap n, (u y)^4) ≤ C*den (∫ y in cap n, (u y)^2) (∫ y in cap n, ‖fderiv ℝ u y‖^2) := by
  let v := fun x=>u (pull n x)
  have hv : ContDiff ℝ q v := by
    apply hu.comp
    unfold pull
    fun_prop
  have hvc : HasCompactSupport v :=
    (compact.comp_smul ((scale_pos n).ne')).comp_homeomorph (Homeomorph.subRight pole)
  have b := hc.2 v hv hvc
  let a := (scale n)⁻¹
  have ha : 0<a := inv_pos.mpr (scale_pos n)
  have fourth : (∫ x in exterior, (v x)^4)=a^3*∫ y in cap n, (u y)^4 :=
    integral_pull n (fun y=>(u y)^4)
  have mass : (∫ x in exterior, (v x)^2)=a^3*∫ y in cap n, (u y)^2 :=
    integral_pull n (fun y=>(u y)^2)
  have energy : (∫ x in exterior, ‖fderiv ℝ v x‖^2)=a*∫ y in cap n, ‖fderiv ℝ u y‖^2 := by
    change (∫ x in exterior, ‖fderiv ℝ (fun z=>u (pull n z)) x‖^2)=_
    simp_rw [pull_fderiv_norm hq n u hu,mul_pow]
    rw [integral_const_mul,integral_pull n (fun y=>‖fderiv ℝ u y‖^2),←mul_assoc]
    congr 1
    dsimp [a]
    field_simp [(scale_pos n).ne']
  rw [fourth,mass,energy,den_scale ha.le] at b
  rw [←mul_left_comm] at b
  by_contra! no
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_left no (pow_pos ha 3))

theorem admissible_cap {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ} (hc : C∈admissibleAt q exterior) (n : ℕ) : C∈admissibleAt q (cap n) :=
  ⟨hc.1,cap_bound hq hc n⟩

end ExteriorOrder

#print axioms ExteriorOrder.admissible_cap
