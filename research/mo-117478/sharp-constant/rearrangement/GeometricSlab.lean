import LevelSlab
open Set MeasureTheory
open scoped Interval
namespace ExteriorGeometricSlab

noncomputable def ballMass (R : ℝ → ℝ) (t : ℝ) := 2*Real.pi/3 * (R t)^3

private lemma derivative_budget {A : ℝ → ℝ} {l h : ℝ} (lh : l≤h)
    (mono : MonotoneOn A (uIcc l h)) : (∫ t in l..h, deriv A t) ≤ A h - A l := by
  have ends := mono (left_mem_uIcc) (right_mem_uIcc) lh
  exact ((uIcc_of_le (sub_nonneg.mpr ends)) ▸ mono.intervalIntegral_deriv_mem_uIcc :
    (∫ t in l..h, deriv A t) ∈ Icc 0 (A h - A l)).2

/-- A geometric level-set inequality implies the sharp half-shell condenser
bound. A is cumulative Dirichlet energy, and 2π R(t)^3/3 is superlevel volume.
Neither cumulative function needs to be absolutely continuous. -/
theorem condenser_cost {R A : ℝ → ℝ} (rad : Antitone R) (eng : Monotone A)
    {l h : ℝ} (lh : l≤h) (pos : 0<R h) (drop : R h<R l)
    (iso : ∀ᵐ t ∂volume.restrict (Icc l h),
      (2*Real.pi*(R t)^2)^2 ≤ deriv A t * (-deriv (ballMass R) t)) :
    2*Real.pi*(h-l)^2/((R h)⁻¹-(R l)⁻¹) ≤ A h-A l := by
  let B : ℝ := 2*Real.pi
  have bp : 0<B := by dsimp [B]; positivity
  let T := fun t => (R t)⁻¹
  have rt {t} (ht : t ∈ Icc l h) : 0<R t := pos.trans_le (rad ht.2)
  have rt' {t} (ht : t ∈ uIcc l h) := rt ((uIcc_of_le lh) ▸ ht)
  have mt : MonotoneOn T (uIcc l h) :=
    fun x hx y hy hxy => (inv_le_inv₀ (rt' hx) (rt' hy)).mpr (rad hxy)
  have Dr : 0<T h-T l := sub_pos.mpr ((inv_lt_inv₀ (pos.trans drop) pos).mpr drop)
  have derR : ∀ᵐ t : ℝ, DifferentiableAt ℝ R t := by
    filter_upwards [rad.neg.ae_differentiableAt] with t ht
    have hn := ht.neg
    change DifferentiableAt ℝ (fun x => - -R x) t at hn
    simpa only [neg_neg] using hn
  have prod : ∀ᵐ t ∂volume.restrict (Icc l h),
      0 ≤ deriv A t ∧ 1 ≤ deriv A t * (deriv T t/B) := by
    filter_upwards [iso,ae_restrict_of_ae derR,ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht dif mem
    have p := rt mem
    have Dm : deriv (ballMass R) t = (B/3)*(3*(R t)^2*deriv R t) := by
      have H : HasDerivAt (ballMass R) ((B/3)*(3*(R t)^2*deriv R t)) t :=
        ((dif.hasDerivAt.fun_pow 3).const_mul (B/3))
      exact H.deriv
    have DT : deriv T t = -(deriv R t)/(R t)^2 := (dif.hasDerivAt.inv p.ne').deriv
    rw [Dm] at ht
    change (B*(R t)^2)^2 ≤ _ at ht
    refine ⟨eng.deriv_nonneg,?_⟩
    rw [DT]
    have cancel : 0<B*(R t)^2 := mul_pos bp (sq_pos_of_pos p)
    have inner : B*(R t)^2 ≤ deriv A t*(-deriv R t) := by
      apply le_of_mul_le_mul_left (a:=B*(R t)^2) _ cancel
      linarith only [ht]
    calc
      1 ≤ (deriv A t*(-deriv R t))/(B*(R t)^2) := (one_le_div cancel).mpr inner
      _ = _ := by ring
  have integralZ : (∫ t in l..h, deriv T t / B) ≤ (T h-T l)/B := by
    rw [intervalIntegral.integral_div]
    exact div_le_div_of_nonneg_right (derivative_budget lh mt) bp.le
  have layer := ExteriorLevelSlab.slab_lower lh (div_pos Dr bp)
    ((eng.monotoneOn _).intervalIntegrable_deriv) (mt.intervalIntegrable_deriv.div_const B) prod integralZ
  have final := layer.trans (derivative_budget lh (eng.monotoneOn _))
  change B*(h-l)^2/(T h-T l) ≤ A h-A l
  rw [div_div_eq_mul_div] at final
  simpa only [mul_comm B] using final
end ExteriorGeometricSlab
#print axioms ExteriorGeometricSlab.condenser_cost
