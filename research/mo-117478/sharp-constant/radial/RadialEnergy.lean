import RadialTransport
import ExteriorOrder

namespace ExteriorRadial
open Set Filter MeasureTheory OMA.S_mo_117478 ExteriorOrder
open scoped Topology

lemma radius_contDiffAt {s : ℝ} (hs : 0 ≤ s) {q : WithTop ℕ∞} : ContDiffAt ℝ q radius s := by
  have h : ContDiffAt ℝ q (fun t : ℝ => 1+t^3) s := by fun_prop
  exact h.rpow_const_of_ne (ne_of_gt (by positivity))

lemma dominatedRadius_compact {g : ℝ → ℝ} (hc : HasCompactSupport g) (F : Space → ℝ)
    (hF : ∀ x, ‖x‖ ≤ F x) : HasCompactSupport (fun x => g (F x)) := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hc.isBounded
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space) M)
  intro x hx
  have hg : g (F x) ≠ 0 → False := by
    intro hn
    have t := hM (subset_tsupport g (show F x ∈ Function.support g from hn))
    have t' : F x ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq,abs_of_nonneg ((norm_nonneg x).trans (hF x))] using t
    exact hx (by simpa [Metric.mem_closedBall] using (hF x).trans t')
  exact not_ne_iff.mp hg

lemma transport_compact {g : ℝ → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (fun x : Space => g (radius ‖x‖)) :=
  dominatedRadius_compact hc _ (fun x => radius_le (norm_nonneg x))

lemma transportRadius_contDiff_one : ContDiff ℝ 1 (fun x : Space => radius ‖x‖) := by
  have h : ContDiff ℝ 1 (fun x : Space => ‖x‖^3) := by
    simpa using (contDiff_norm_rpow (E := Space) (by norm_num : (1:ℝ)<3))
  exact (contDiff_const.add h).rpow_const_of_ne (fun x => ne_of_gt (by positivity))

lemma transport_contDiff_of_flat {q : WithTop ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ q g)
    (flat : g =ᶠ[𝓝 1] fun _ => g 1) : ContDiff ℝ q (fun x : Space => g (radius ‖x‖)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := g 1)).congr_of_eventuallyEq
    have h : Tendsto (fun x : Space => radius ‖x‖) (𝓝 0) (𝓝 1) := by
      simpa [radius] using (transportRadius_contDiff_one.continuous.continuousAt (x := (0:Space))).tendsto
    exact h.eventually flat
  · exact hg.contDiffAt.comp x ((radius_contDiffAt (norm_nonneg x)).comp x (contDiffAt_norm ℝ hx))

lemma radial_fderiv_norm {g : ℝ → ℝ} {x : Space} (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g ‖x‖) :
    ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖ = |deriv g ‖x‖| := by
  have hn := (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  have h := hg.hasDerivAt.comp_hasFDerivAt x hn.hasFDerivAt
  change ‖fderiv ℝ (g ∘ norm) x‖ = _
  rw [h.fderiv,norm_smul,norm_fderiv_norm hn,mul_one,Real.norm_eq_abs]

lemma integral_mono_off_origin {f k : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hi : Integrable k)
    (h : ∀ x, x ≠ 0 → f x ≤ k x) : (∫ x, f x) ≤ ∫ x, k x :=
  integral_mono_of_nonneg (.of_forall hn) hi (((volume : Measure Space).ae_ne 0).mono h)

set_option maxHeartbeats 800000 in
/-- The radial volume transport contracts the ambient Dirichlet integral. -/
theorem energy_transport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x : Space, ‖fderiv ℝ (fun y : Space => g (radius ‖y‖)) x‖^2) ≤
      ∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2 := by
  have hD := hg.differentiable one_ne_zero
  have hdc : Continuous (fun s => (deriv g s)^2) := hg.continuous_deriv_one.pow 2
  have hds : HasCompactSupport (fun s => (deriv g s)^2) :=
    hc.deriv.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have hI : Integrable (fun x : Space => (deriv g (radius ‖x‖))^2) :=
    (hdc.comp transportRadius_contDiff_one.continuous).integrable_of_hasCompactSupport (transport_compact hds)
  calc
    _ ≤ ∫ x : Space, (deriv g (radius ‖x‖))^2 := by
      refine integral_mono_off_origin (fun x => sq_nonneg _) hI ?_
      intro x hx
      let s := ‖x‖
      have hc' := ((hD (radius s)).hasDerivAt.comp s (radius_deriv (norm_nonneg x)))
      change ‖fderiv ℝ (fun y : Space => (g ∘ radius) ‖y‖) x‖^2 ≤ _
      rw [radial_fderiv_norm hx hc'.differentiableAt,hc'.deriv,sq_abs,mul_pow]
      have hj := jac_bounds (norm_nonneg x)
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [mul_nonneg hj.1 (sub_nonneg.mpr hj.2)])
    _ = ∫ x in exterior, (deriv g ‖x‖)^2 := integral_transport (fun r => (deriv g r)^2)
    _ = _ := by
      apply setIntegral_congr_fun (measurableSet_lt measurable_const continuous_norm.measurable)
      intro x hx
      have hx0 : x ≠ 0 := by rintro rfl; norm_num [exterior] at hx
      simp only [radial_fderiv_norm hx0 (hD ‖x‖),sq_abs]

/-- A whole-space admissible constant controls the exterior radial tests whose transported
functions belong to the same class. -/
theorem radial_bound_of_transport {q : WithTop ℕ∞} (_hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ admissibleAt q Set.univ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hv : ContDiff ℝ q (fun x : Space => g (radius ‖x‖))) :
    (∫ x in exterior, (g ‖x‖)^4) ≤ C * den (∫ x in exterior, (g ‖x‖)^2)
      (∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2) := by
  have h := hC.2 _ hv (transport_compact hc)
  simp only [Measure.restrict_univ] at h
  have h2 := integral_transport (fun r => (g r)^2)
  have h4 := integral_transport (fun r => (g r)^4)
  rw [← h4,← h2]
  refine h.trans <| mul_le_mul_of_nonneg_left ?_ hC.1
  unfold den
  gcongr
  exact energy_transport hg hc

theorem radial_bound_one {C : ℝ} (hC : C ∈ admissibleAt 1 Set.univ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x in exterior, (g ‖x‖)^4) ≤ C * den (∫ x in exterior, (g ‖x‖)^2)
      (∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2) :=
  radial_bound_of_transport le_rfl hC hg hc (hg.comp transportRadius_contDiff_one)

theorem radial_bound_flat {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ admissibleAt q Set.univ) {g : ℝ → ℝ} (hg : ContDiff ℝ q g)
    (hc : HasCompactSupport g) (flat : g =ᶠ[𝓝 1] fun _ => g 1) :
    (∫ x in exterior, (g ‖x‖)^4) ≤ C * den (∫ x in exterior, (g ‖x‖)^2)
      (∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2) :=
  radial_bound_of_transport hq hC (hg.of_le hq) hc (transport_contDiff_of_flat hg flat)

end ExteriorRadial
#print axioms ExteriorRadial.energy_transport
#print axioms ExteriorRadial.radial_bound_one
#print axioms ExteriorRadial.radial_bound_flat
