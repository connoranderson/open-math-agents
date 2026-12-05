import ExteriorDistribution

namespace ExteriorDistribution
open Set MeasureTheory OMA.S_mo_117478
open scoped ENNReal Interval

/-- Cumulative exterior gradient variation at absolute-value thresholds.
The weak upper inequality gives exact strict-lower, weak-upper band differences. -/
noncomputable def variation (w : Space → ℝ) (t : ℝ) : ℝ :=
  ∫ x in {y | |w y| ≤ t}, ‖fderiv ℝ w x‖ ∂μ

theorem variation_integrable {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) :
    Integrable (fun x => ‖fderiv ℝ w x‖) μ :=
  (((hw.continuous_fderiv (by norm_num)).norm).integrable_of_hasCompactSupport (hs.fderiv ℝ).norm).integrableOn

theorem variation_nonneg (w : Space → ℝ) (t : ℝ) : 0 ≤ variation w t :=
  integral_nonneg fun _ => norm_nonneg _

theorem variation_le {w : Space → ℝ} (hi : Integrable (fun x => ‖fderiv ℝ w x‖) μ) (t : ℝ) :
    variation w t ≤ ∫ x in exterior, ‖fderiv ℝ w x‖ :=
  setIntegral_le_integral hi (.of_forall fun _ => norm_nonneg _)

theorem variation_mono {w : Space → ℝ} (hi : Integrable (fun x => ‖fderiv ℝ w x‖) μ) :
    Monotone (variation w) := by
  intro a b ab
  exact setIntegral_mono_set hi.integrableOn (.of_forall fun x => norm_nonneg _)
    (.of_forall fun x hx => le_trans hx ab)

theorem variation_band {w : Space → ℝ} (hw : Continuous w)
    (hi : Integrable (fun x => ‖fderiv ℝ w x‖) μ) {l h : ℝ} (lh : l ≤ h) :
    (∫ x in {y | l < |w y| ∧ |w y| ≤ h}, ‖fderiv ℝ w x‖ ∂μ) = variation w h - variation w l := by
  have sub : {x | |w x| ≤ l} ⊆ {x | |w x| ≤ h} := fun _ hx => hx.trans lh
  have eq : {x | l < |w x| ∧ |w x| ≤ h} = {x | |w x| ≤ h} \ {x | |w x| ≤ l} := by
    ext x
    simp [and_comm]
  rw [eq]
  exact setIntegral_sdiff (measurableSet_le hw.abs.measurable measurable_const) hi.integrableOn sub

/-- The integral of the ordinary derivative on all positive levels is bounded
by the total variation, including when the cumulative function has jumps or
singular continuous variation. -/
theorem derivative_variation_budget {w : Space → ℝ}
    (hi : Integrable (fun x => ‖fderiv ℝ w x‖) μ) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (deriv (variation w) t)) ≤
      ENNReal.ofReal (∫ x in exterior, ‖fderiv ℝ w x‖) := by
  let V := variation w
  have mono : Monotone V := variation_mono hi
  have finiteBudget (n : ℕ) :
      (∫⁻ t in Ioc 0 (n:ℝ), ENNReal.ofReal (deriv V t)) ≤
        ENNReal.ofReal (∫ x in exterior, ‖fderiv ℝ w x‖) := by
    have nonneg : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have loc : MonotoneOn V (uIcc 0 (n:ℝ)) := mono.monotoneOn _
    have inte := (intervalIntegrable_iff_integrableOn_Ioc_of_le nonneg).mp loc.intervalIntegrable_deriv
    rw [← ofReal_integral_eq_lintegral_ofReal inte (.of_forall (fun x => mono.deriv_nonneg)),
      ← intervalIntegral.integral_of_le nonneg]
    apply ENNReal.ofReal_le_ofReal
    have ends := sub_nonneg.mpr (mono nonneg)
    have bound := ((uIcc_of_le ends) ▸ loc.intervalIntegral_deriv_mem_uIcc :
      (∫ t in (0:ℝ)..(n:ℝ), deriv V t) ∈ Icc 0 (V n - V 0)).2
    exact bound.trans ((sub_le_self _ (variation_nonneg w 0)).trans (variation_le hi _))
  have cover : (⋃ n : ℕ, Ioc (0:ℝ) (n:ℝ)) = Ioi 0 :=
    iUnion_Ioc_eq_Ioi_self_iff.mpr (fun x _ => exists_nat_ge x)
  have inc : Monotone (fun n : ℕ => Ioc (0:ℝ) (n:ℝ)) := fun _ _ le =>
    Ioc_subset_Ioc_right (Nat.cast_le.mpr le)
  rw [←cover,setLIntegral_iUnion_of_directed _ inc.directed_le]
  exact iSup_le finiteBudget

end ExteriorDistribution
#print axioms ExteriorDistribution.variation_band
#print axioms ExteriorDistribution.derivative_variation_budget
