import Mathlib

open MeasureTheory Set
open scoped Interval
namespace ExteriorShellCapacity

private lemma positive_on {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ x ∈ uIcc a b, 0 < x := by
  rw [uIcc_of_le hab]
  exact fun _ hx => ha.trans_le hx.1

private lemma inv_sq_cont {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (uIcc a b) :=
  (continuous_id.pow 2).continuousOn.inv₀
    (fun x hx => pow_ne_zero _ (positive_on ha hab x hx).ne')

theorem reciprocal_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, (r ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => r⁻¹) (f' := fun r => -((r ^ 2)⁻¹))
    (fun x hx => hasDerivAt_inv (positive_on ha hab x hx).ne')
    ((inv_sq_cont ha hab).intervalIntegrable.neg (μ := volume))
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- Least weighted energy with given values at the two boundary radii.
Multiplication by 2π gives the Dirichlet energy on a three-dimensional half-shell. -/
theorem shell_lower {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f g : ℝ → ℝ} (hd : ∀ r ∈ uIcc a b, HasDerivAt f (g r) r)
    (hg : ContinuousOn g (uIcc a b)) :
    (f b - f a)^2 / (a⁻¹ - b⁻¹) ≤ ∫ r in a..b, r^2 * (g r)^2 := by
  let A := (f b - f a) / (a⁻¹ - b⁻¹)
  have D : 0 < a⁻¹ - b⁻¹ := sub_pos.mpr (inv_lt_inv₀ (ha.trans hab) ha |>.mpr hab)
  have hr := inv_sq_cont ha hab.le
  have L : ContinuousOn (fun r : ℝ => (2*A)*g r - A^2 * (r^2)⁻¹) (uIcc a b) :=
    (continuousOn_const.mul hg).sub (continuousOn_const.mul hr)
  have R : ContinuousOn (fun r : ℝ => r^2 * (g r)^2) (uIcc a b) :=
    (continuous_id.pow 2).continuousOn.mul (hg.pow 2)
  have comp := intervalIntegral.integral_mono_on (μ:=volume) hab.le L.intervalIntegrable R.intervalIntegrable
    (fun r h => by
      have h0 := ha.trans_le h.1
      have hn := sq_nonneg (r * g r - A/r)
      field_simp [ne_of_gt h0] at hn ⊢
      nlinarith)
  rw [intervalIntegral.integral_sub (f:=fun r => 2*A*g r) (g:=fun r : ℝ => A^2*(r^2)⁻¹)
    ((continuousOn_const.mul hg).intervalIntegrable)
    ((continuousOn_const.mul hr).intervalIntegrable),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg.intervalIntegrable,
    reciprocal_integral ha hab.le] at comp
  convert comp using 1
  dsimp only [A]
  generalize a⁻¹ - b⁻¹ = t at D ⊢
  field_simp [ne_of_gt D]
  ring

/-- The harmonic function affine in reciprocal radius realizes this least energy. -/
theorem shell_attained {a b : ℝ} (ha : 0 < a) (hab : a < b) (v w : ℝ) :
    ∃ f g : ℝ → ℝ, f a = v ∧ f b = w ∧
      (∀ r ∈ uIcc a b, HasDerivAt f (g r) r) ∧
      (∫ r in a..b, r^2 * (g r)^2) = (w-v)^2 / (a⁻¹-b⁻¹) := by
  let A := (w-v)/(a⁻¹-b⁻¹)
  have D : 0 < a⁻¹-b⁻¹ := sub_pos.mpr (inv_lt_inv₀ (ha.trans hab) ha |>.mpr hab)
  refine ⟨fun r => v+A*(a⁻¹-r⁻¹),fun r => A*(r^2)⁻¹,by simp,?_,?_,?_⟩
  · dsimp only [A]
    rw [div_mul_cancel₀ _ D.ne']
    ring
  · intro r hr
    simpa using (((hasDerivAt_inv (positive_on ha hab.le r hr).ne').const_sub a⁻¹).const_mul A).const_add v
  · calc
      (∫ r in a..b, r^2 * (A*(r^2)⁻¹)^2) = ∫ r in a..b, A^2*(r^2)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp
        field_simp [(positive_on ha hab.le r hr).ne']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,reciprocal_integral ha hab.le]
        dsimp only [A]
        generalize a⁻¹ - b⁻¹ = t at D ⊢
        field_simp [ne_of_gt D]
end ExteriorShellCapacity
#print axioms ExteriorShellCapacity.shell_lower
#print axioms ExteriorShellCapacity.shell_attained
