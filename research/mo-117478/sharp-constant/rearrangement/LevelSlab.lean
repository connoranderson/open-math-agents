import Mathlib
open MeasureTheory Set
open scoped Interval
namespace ExteriorLevelSlab

private lemma young {e z : ℝ} (he : 0 ≤ e) (hez : 1 ≤ e*z) (L : ℝ) :
    2*L - L^2*z ≤ e := by
  have epos : 0 < e := lt_of_le_of_ne he (by rintro rfl; norm_num at hez)
  apply le_of_mul_le_mul_left (a:=e) _ epos
  nlinarith [sq_nonneg (e-L),mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hez)]

/-- Compare a level slab with a reciprocal-radius condenser. The one-sided
bound on the integral of z allows jumps of the radius distribution. With e
equal to the level energy divided by 2π, the coarea/isoperimetric input is
the product bound e z ≥ 1 almost everywhere. -/
theorem slab_lower {l h D : ℝ} (lh : l ≤ h) (pos : 0 < D)
    {e z : ℝ → ℝ}
    (ie : IntervalIntegrable e volume l h) (iz : IntervalIntegrable z volume l h)
    (localBound : ∀ᵐ t ∂volume.restrict (Icc l h), 0 ≤ e t ∧ 1 ≤ e t * z t)
    (budget : (∫ t in l..h, z t) ≤ D) :
    (h-l)^2/D ≤ ∫ t in l..h, e t := by
  let L := (h-l)/D
  have ic : IntervalIntegrable (fun _ : ℝ => 2*L) volume l h := intervalIntegrable_const
  have im : IntervalIntegrable (fun t => L^2*z t) volume l h := iz.const_mul _
  have pointwise : (fun t => 2*L - L^2*z t) ≤ᵐ[volume.restrict (Icc l h)] e := by
    filter_upwards [localBound] with t ht using young ht.1 ht.2 L
  have comparison := intervalIntegral.integral_mono_ae_restrict lh (ic.sub im) ie pointwise
  change (∫ t in l..h, 2*L - L^2*z t) ≤ _ at comparison
  rw [intervalIntegral.integral_sub ic im,intervalIntegral.integral_const_mul (L^2),
    intervalIntegral.integral_const,smul_eq_mul] at comparison
  have step : (h-l)*(2*L) - L^2*D ≤ ∫ t in l..h, e t :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left budget (sq_nonneg L)) _).trans comparison
  convert step using 1
  dsimp only [L]
  field_simp [pos.ne']
  ring

end ExteriorLevelSlab
#print axioms ExteriorLevelSlab.slab_lower
