import SmoothFold
import EnergyMedian

namespace ExteriorSmoothFold
open Filter MeasureTheory OMA.S_mo_117478
open scoped Topology

noncomputable def reflection : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i=0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma reflection_coord (x : Space) (i : Fin 3) :
    reflection x i = if i=0 then -x i else x i := by
  by_cases h : i=0 <;> simp [reflection, LinearIsometryEquiv.piLpCongrRight_apply,h]

lemma fold_zero_left {x : Space} (hx : x 0 < 0) : fold 0 x=reflection x := by
  ext i
  by_cases hi : i=0 <;> simp [coord,reflection_coord,hi,Real.sqrt_sq_eq_abs,abs_of_neg hx]

lemma fold_zero_right {x : Space} (hx : 0 < x 0) : fold 0 x=x := by
  ext i
  by_cases hi : i=0 <;> simp [coord,hi,Real.sqrt_sq_eq_abs,abs_of_pos hx]

lemma folded_integrable (f : Space→ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    {e : ℝ} (he : 0≤e) : Integrable (fun x => f (fold e x)) :=
  (hf.comp (fold_lipschitz he).continuous).integrable_of_hasCompactSupport (compact_fold hc he)

lemma integral_fold_zero (f : Space→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, f (fold 0 x)) = 2 * ∫ x in half, f x := by
  have l : (∫ x in ExteriorMedian.left 0, f (fold 0 x)) = ∫ x in half, f x := by
    have dm : reflection ⁻¹' half = ExteriorMedian.left 0 := by
      ext x
      change (0 < reflection x 0) ↔ x 0 < 0
      simp [reflection_coord]
    calc _ = (∫ x in ExteriorMedian.left 0, f (reflection x)) := by
               apply setIntegral_congr_fun (ExteriorMedian.left_measurable _)
               exact fun x hx => congrArg f (fold_zero_left hx)
         _ = _ := by rw [← dm]; exact reflection.measurePreserving.setIntegral_preimage_emb
                       reflection.toHomeomorph.measurableEmbedding f half
  have hm : MeasurableSet half := measurableSet_lt measurable_const ExteriorMedian.coordinate.measurable
  have r : (∫ x in ExteriorMedian.right 0, f (fold 0 x)) = ∫ x in half, f x := by
    apply setIntegral_congr_fun hm
    exact fun x hx => congrArg f (fold_zero_right hx)
  have s := ExteriorMedian.split_integral (folded_integrable f hf hc le_rfl) 0
  linarith

noncomputable def epsilon (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma epsilon_pos (n : ℕ) : 0<epsilon n := by unfold epsilon; positivity

lemma fold_limit (x : Space) : Tendsto (fun n => fold (epsilon n) x) atTop (𝓝 (fold 0 x)) := by
  have h : Continuous (fun e : ℝ => fold e x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    change Continuous (fun e : ℝ => if i=0 then Real.sqrt ((x 0)^2+e) else x i)
    by_cases hi : i=0 <;> simp only [hi,if_true,if_false] <;> fun_prop
  exact h.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- Integrals of continuous compactly supported observables along the smooth folds converge
    to twice the corresponding integral on the positive half-space. -/
theorem integral_fold_limit (f : Space→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => ∫ x, f (fold (epsilon n) x)) atTop (𝓝 (2*∫ x in half, f x)) := by
  classical
  rw [← integral_fold_zero f hf hc]
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
  obtain ⟨M,hM⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let ball := Metric.closedBall (0 : Space) R
  apply tendsto_integral_of_dominated_convergence (ball.indicator (fun _ => M))
  · exact fun n => (hf.comp (fold_lipschitz (epsilon_pos n).le).continuous).aestronglyMeasurable
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const ((isCompact_closedBall (0 : Space) R).measure_ne_top))
  · intro n
    apply ae_of_all
    intro x
    by_cases hx : x∈ball
    · rw [Set.indicator_of_mem hx]
      exact hM (Set.mem_range_self _)
    · rw [Set.indicator_of_notMem hx]
      have out : f (fold (epsilon n) x)=0 := by
        by_contra nonzero
        exact hx (support_subset (epsilon_pos n).le hR nonzero)
      simp [out]
  · exact ae_of_all _ fun x => hf.continuousAt.tendsto.comp (fold_limit x)

end ExteriorSmoothFold
#print axioms ExteriorSmoothFold.integral_fold_limit
