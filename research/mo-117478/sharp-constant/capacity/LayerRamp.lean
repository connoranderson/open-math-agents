import SmoothTransition
import CapacityInput

open Set MeasureTheory OMA.S_mo_117478
namespace ExteriorDistribution

private theorem deriv_low {S : ℝ → ℝ} (ds : Differentiable ℝ S)
    (p : ∀ x ≤ 0, S x = 0) {t : ℝ} (ht : t ≤ 0) : deriv S t = 0 := by
  rw [← (ds t).derivWithin (uniqueDiffWithinAt_Iic t)]
  rw [derivWithin_congr (s := Iic t) (f := fun _ => (0 : ℝ)) (fun x hx => p x ((show x ≤ t from hx).trans ht)) (p t ht)]
  simp

private theorem deriv_high {S : ℝ → ℝ} (ds : Differentiable ℝ S)
    (p : ∀ x ≥ 1, S x = 1) {t : ℝ} (ht : 1 ≤ t) : deriv S t = 0 := by
  rw [← (ds t).derivWithin (uniqueDiffWithinAt_Ici t)]
  rw [derivWithin_congr (s := Ici t) (f := fun _ => (1 : ℝ)) (fun x hx => p x (ht.trans hx)) (p t ht)]
  simp

noncomputable def ramp (S : ℝ → ℝ) (l h t : ℝ) : ℝ :=
  S ((t-l)/(h-l)) + S ((-t-l)/(h-l))

private theorem ramp_deriv {S : ℝ → ℝ} (ds : Differentiable ℝ S) (l h t : ℝ) :
    HasDerivAt (ramp S l h)
      ((deriv S ((t-l)/(h-l)) - deriv S ((-t-l)/(h-l)))/(h-l)) t := by
  have a := (ds ((t-l)/(h-l))).hasDerivAt.comp t (((hasDerivAt_id t).sub_const l).div_const (h-l))
  have b := (ds ((-t-l)/(h-l))).hasDerivAt.comp t (((hasDerivAt_id t).neg.sub_const l).div_const (h-l))
  convert a.add b using 1 <;> first | rfl | ring

def band (u : Space → ℝ) (l h : ℝ) : Set Space := {x | l < |u x| ∧ |u x| ≤ h}

theorem exists_layer_ramp {u : Space → ℝ} (du : ContDiff ℝ 1 u) (cu : HasCompactSupport u)
    {l h K : ℝ} (hl : 0 ≤ l) (lh : l < h) (hK : 1 < K) :
    ∃ w : Space → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, h ≤ |u x| → w x = 1) ∧
      ∀ x, ‖fderiv ℝ w x‖ ≤ (K/(h-l)) * (band u l h).indicator (fun y => ‖fderiv ℝ u y‖) x := by
  classical
  obtain ⟨S, smooth, mono, low, high, cap⟩ := ExteriorSmoothTransition.exists_step hK
  have ds : Differentiable ℝ S := smooth.differentiable (by simp)
  have d : 0 < h-l := sub_pos.mpr lh
  have sNonneg (t : ℝ) : 0 ≤ S t := by
    by_cases ht : t ≤ 0
    · simp [low t ht]
    · simpa [low 0 le_rfl] using mono (le_of_not_ge ht)
  have zs : ramp S l h 0 = 0 := by
    simp [ramp, low _ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) d.le)]
  have rs : ContDiff ℝ 1 (ramp S l h) := by
    have smooth1 : ContDiff ℝ 1 S := smooth.of_le (by simp)
    unfold ramp
    fun_prop
  refine ⟨ramp S l h ∘ u, rs.comp du, cu.comp_left zs, ?_, ?_, ?_⟩
  · exact fun x => add_nonneg (sNonneg _) (sNonneg _)
  · intro x hx
    change S ((u x-l)/(h-l)) + S ((-u x-l)/(h-l)) = 1
    rcases le_total 0 (u x) with hs | hs
    · rw [abs_of_nonneg hs] at hx
      rw [high _ ((le_div_iff₀ d).2 (by linarith)), low _ (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le), add_zero]
    · rw [abs_of_nonpos hs] at hx
      rw [low _ (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le), high _ ((le_div_iff₀ d).2 (by linarith)), zero_add]
  · intro x
    rw [((ramp_deriv ds l h (u x)).comp_hasFDerivAt x ((du.differentiable (by simp)) x).hasFDerivAt).fderiv,
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos d]
    by_cases hx : x ∈ band u l h
    · rw [indicator_of_mem hx]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply div_le_div_of_nonneg_right _ d.le
      exact abs_le.mpr ⟨by linarith [(cap ((u x-l)/(h-l))).1, (cap ((-u x-l)/(h-l))).2],
        by linarith [(cap ((u x-l)/(h-l))).2, (cap ((-u x-l)/(h-l))).1]⟩
    · rw [indicator_of_notMem hx, mul_zero]
      change ¬ (l < |u x| ∧ |u x| ≤ h) at hx
      suffices z : deriv S ((u x-l)/(h-l)) = 0 ∧ deriv S ((-u x-l)/(h-l)) = 0 by simp [z.1,z.2]
      by_cases small : |u x| ≤ l
      · obtain ⟨minus,plus⟩ := abs_le.mp small
        exact ⟨deriv_low ds low (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le),
          deriv_low ds low (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le)⟩
      · have big : h < |u x| := lt_of_not_ge (fun p => hx ⟨lt_of_not_ge small, p⟩)
        rcases le_total 0 (u x) with hs | hs
        · rw [abs_of_nonneg hs] at big
          exact ⟨deriv_high ds high ((le_div_iff₀ d).2 (by linarith)),
            deriv_low ds low (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le)⟩
        · rw [abs_of_nonpos hs] at big
          exact ⟨deriv_low ds low (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le),
            deriv_high ds high ((le_div_iff₀ d).2 (by linarith))⟩

end ExteriorDistribution
#print axioms ExteriorDistribution.exists_layer_ramp
