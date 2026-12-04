import OMAStatements.S_mo_117478

open MeasureTheory OMA.S_mo_117478

namespace ExteriorOrder

/-- GN constants tested on compactly supported functions of the specified differentiability order. -/
def admissibleAt (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0 ≤ C ∧
  ∀ u : Space → ℝ, ContDiff ℝ q u → HasCompactSupport u →
    (∫ x in s, (u x)^4) ≤ C * den (∫ x in s, (u x)^2) (∫ x in s, ‖fderiv ℝ u x‖^2)}


private theorem pow_integrable (f : Space → ℝ) (cont : Continuous f) (cpt : HasCompactSupport f)
    (n : ℕ) (hn : n≠0) : Integrable (fun x => (f x)^n) := by
  have support : HasCompactSupport ((fun z : ℝ => z^n) ∘ f) :=
    cpt.comp_left (g:=fun z : ℝ => z^n) (zero_pow hn)
  exact (cont.pow n).integrable_of_hasCompactSupport support

/-- The three ambient moment densities of a smooth compact test are integrable. -/
theorem test_integrable {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u) :
    Integrable (fun x => (u x)^4) ∧ Integrable (fun x => (u x)^2) ∧
    Integrable (fun x => ‖fderiv ℝ u x‖^2) := by
  have der : Continuous (fderiv ℝ u) := hu.continuous_fderiv (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))
  exact ⟨pow_integrable u hu.continuous hc 4 (by decide),
    pow_integrable u hu.continuous hc 2 (by decide),
    pow_integrable _ der.norm (hc.fderiv ℝ).norm 2 (by decide)⟩

/-- Positivity of the fourth moment forces positivity of the second on every restricted set. -/
theorem square_pos_of_fourth_pos {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u)
    (hc : HasCompactSupport u) (s : Set Space) (h : 0 < ∫ x in s, (u x)^4) :
    0 < ∫ x in s, (u x)^2 := by
  obtain ⟨i4,i2,_⟩ := test_integrable hq u hu hc
  have h4 := (integral_pos_iff_support_of_nonneg (f:=fun x => (u x)^4)
    (fun x => by positivity) (i4.integrableOn (s:=s))).mp h
  apply (integral_pos_iff_support_of_nonneg (f:=fun x => (u x)^2)
    (fun x => by positivity) (i2.integrableOn (s:=s))).mpr
  have same : Function.support (fun x => (u x)^4) = Function.support (fun x => (u x)^2) := by
    ext x
    simp [Function.mem_support]
  rwa [← same]

private theorem pullback {q : WithTop ℕ∞} (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u)
    (s : Set Space) (e : Space ≃ₜ Space) (smooth : ContDiff ℝ q e)
    (pres : MeasurePreserving e volume volume) (domain : e ⁻¹' s = half)
    (energy : ∀ x, ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖) :
    ∃ v : Space → ℝ, ContDiff ℝ q v ∧ HasCompactSupport v ∧
      (∫ x in half, (v x)^4) = (∫ x in s, (u x)^4) ∧
      (∫ x in half, (v x)^2) = (∫ x in s, (u x)^2) ∧
      (∫ x in half, ‖fderiv ℝ v x‖^2) = (∫ x in s, ‖fderiv ℝ u x‖^2) := by
  have change (g : Space → ℝ) : (∫ x in half, g (e x)) = ∫ x in s, g x := by
    rw [← domain]
    exact pres.setIntegral_preimage_emb e.measurableEmbedding g s
  refine ⟨u ∘ e, hu.comp smooth, hc.comp_homeomorph e, change (fun x => (u x)^4),
    change (fun x => (u x)^2), ?_⟩
  simpa only [energy] using change (fun x => ‖fderiv ℝ u x‖^2)

/-- Both sides of an arbitrary coordinate plane are isometric copies of the fixed half-space. -/
theorem translated_test {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u)
    (t : ℝ) (right : Bool) :
    let s : Set Space := if right then {x | t < x 0} else {x | x 0 < t}
    ∃ v : Space → ℝ, ContDiff ℝ q v ∧ HasCompactSupport v ∧
      (∫ x in half, (v x)^4) = (∫ x in s, (u x)^4) ∧
      (∫ x in half, (v x)^2) = (∫ x in s, (u x)^2) ∧
      (∫ x in half, ‖fderiv ℝ v x‖^2) = (∫ x in s, ‖fderiv ℝ u x‖^2) := by
  let a : Space := EuclideanSpace.single 0 t
  have ha : a 0=t := by simp [a]
  cases right with
  | false =>
    let e := (Homeomorph.neg Space).trans (Homeomorph.addLeft a)
    apply pullback u hu hc {x | x 0 < t} e
    · change ContDiff ℝ _ (fun x : Space => a + -x)
      fun_prop
    · exact (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)
    · ext x
      change (a + -x) 0 < t ↔ 0 < x 0
      simp [PiLp.add_apply,PiLp.neg_apply,ha]
    · intro x
      have inner : HasFDerivAt (fun y : Space => a + -y) (-(ContinuousLinearMap.id ℝ Space)) x := by
        simpa using ((hasFDerivAt_id (𝕜:=ℝ) x).neg.const_add a)
      have du := ((hu.differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))).differentiableAt (x:=a + -x)).hasFDerivAt.comp x inner
      change ‖fderiv ℝ (u ∘ (fun y : Space => a + -y)) x‖ = _
      rw [du.fderiv, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, norm_neg]
      rfl
  | true =>
    apply pullback u hu hc {x | t < x 0} (Homeomorph.addLeft a)
    · change ContDiff ℝ _ (fun x : Space => a + x)
      fun_prop
    · exact measurePreserving_add_left volume a
    · ext x
      change t < (a+x) 0 ↔ 0 < x 0
      simp [PiLp.add_apply,ha]
    · intro x
      exact congrArg _ (fderiv_comp_add_left (𝕜:=ℝ) (f:=u) (x:=x) a)

/-- A constant admissible on the fixed half-space works on either side of any parallel plane. -/
theorem translated_admissible {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ} (hC : C ∈ admissibleAt q half) (t : ℝ) (right : Bool) :
    C ∈ admissibleAt q (if right then {x | t < x 0} else {x | x 0 < t}) := by
  refine ⟨hC.1, fun u hu hc => ?_⟩
  obtain ⟨v,hv,vc,e4,e2,ed⟩ := translated_test hq u hu hc t right
  simpa only [e4,e2,ed] using hC.2 v hv vc

end ExteriorOrder

#print axioms ExteriorOrder.translated_test
#print axioms ExteriorOrder.translated_admissible
#print axioms ExteriorOrder.square_pos_of_fourth_pos
