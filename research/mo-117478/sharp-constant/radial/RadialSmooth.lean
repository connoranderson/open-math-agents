import RadialEnergy
import RadialClass

/-! Regularization at the origin preserves the radial bound for arbitrary smooth profiles. -/
namespace ExteriorRadial
open Set Filter MeasureTheory OMA.S_mo_117478 ExteriorOrder
open scoped Topology
noncomputable section

private def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private def reg (n : ℕ) (s : ℝ) := Real.sqrt (s^2+eps n)
private def smoothRadius (n : ℕ) (x : Space) := radius (reg n ‖x‖)

private lemma reg_pos (n : ℕ) (s : ℝ) : 0 < reg n s :=
  Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n))

private lemma reg_ge (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : s ≤ reg n s := by
  rw [← Real.sqrt_sq hs]
  exact Real.sqrt_le_sqrt (by simpa [Real.sqrt_sq hs] using le_add_of_nonneg_right (a := s^2) (eps_pos n).le)

private lemma smoothRadius_ge (n : ℕ) (x : Space) : ‖x‖ ≤ smoothRadius n x :=
  (reg_ge n (norm_nonneg x)).trans (radius_le (reg_pos n _).le)

private lemma smoothRadius_smooth (n : ℕ) (q : WithTop ℕ∞) : ContDiff ℝ q (smoothRadius n) := by
  have hb : ContDiff ℝ q (fun x : Space => ‖x‖^2 + eps n) := (contDiff_id.norm_sq ℝ).add contDiff_const
  have hs : ContDiff ℝ q (fun x : Space => reg n ‖x‖) :=
    hb.sqrt (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n)).ne')
  exact contDiff_iff_contDiffAt.mpr (fun x => (radius_contDiffAt (reg_pos n _).le).comp x hs.contDiffAt)

private lemma reg_deriv (n : ℕ) (s : ℝ) : HasDerivAt (reg n) (s / reg n s) s := by
  have hb : HasDerivAt (fun t : ℝ => t^2+eps n) (2*s) s := by
    simpa using ((hasDerivAt_id s).pow 2).add_const (eps n)
  convert hb.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n)).ne' using 1
  · rfl
  · change s / reg n s = 2*s / (2*reg n s)
    field_simp [(reg_pos n s).ne']

private theorem regularized_integrals {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ x : Space, f (smoothRadius n x)) atTop (𝓝 (∫ x in exterior, f ‖x‖)) := by
  rw [← integral_transport f]
  obtain ⟨M,hM⟩ := hf.bounded_above_of_compact_support hc
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hc.isBounded
  let K := Metric.closedBall (0:Space) B
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKi : Integrable (K.indicator (fun _ : Space => M)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_ne_top)
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (hf.comp (smoothRadius_smooth n 1).continuous).aestronglyMeasurable) hKi ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · simpa [indicator_of_mem hx] using hM (smoothRadius n x)
    · have zero : f (smoothRadius n x) = 0 := by
        by_contra hn
        have hm := hB (subset_tsupport f (show smoothRadius n x ∈ Function.support f from hn))
        have hle : smoothRadius n x ≤ B := by
          simpa [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg ((norm_nonneg x).trans (smoothRadius_ge n x))] using hm
        exact hx (by simpa [K,Metric.mem_closedBall] using (smoothRadius_ge n x).trans hle)
      simp [zero,indicator_of_notMem hx]
  · apply Eventually.of_forall
    intro x
    have hε : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hr : Tendsto (fun n => reg n ‖x‖) atTop (𝓝 ‖x‖) := by
      conv_rhs => rw [← Real.sqrt_sq (norm_nonneg x)]
      simpa only [reg,add_zero,Function.comp_def] using
        (Real.continuous_sqrt.tendsto (‖x‖^2+(0:ℝ))).comp
          ((tendsto_const_nhds (x := ‖x‖^2)).add hε)
    exact hf.continuousAt.tendsto.comp ((radius_contDiffAt (q:=1) (norm_nonneg x)).continuousAt.tendsto.comp hr)

set_option maxHeartbeats 800000 in
private theorem regularized_energy {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (n : ℕ) : (∫ x : Space, ‖fderiv ℝ (fun y : Space => g (smoothRadius n y)) x‖^2) ≤
      ∫ x : Space, (deriv g (smoothRadius n x))^2 := by
  have hd := hg.differentiable one_ne_zero
  have hc' : HasCompactSupport (fun s => (deriv g s)^2) :=
    hc.deriv.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have hi : Integrable (fun x => (deriv g (smoothRadius n x))^2) :=
    ((hg.continuous_deriv_one.pow 2).comp (smoothRadius_smooth n 1).continuous).integrable_of_hasCompactSupport
      (dominatedRadius_compact hc' _ (smoothRadius_ge n))
  refine integral_mono_off_origin (fun x => sq_nonneg _) hi ?_
  intro x hx
  let s := ‖x‖
  let t := reg n s
  have ds := ((hd (radius t)).hasDerivAt.comp t (radius_deriv (reg_pos n s).le)).comp s (reg_deriv n s)
  change ‖fderiv ℝ (fun y : Space => ((g ∘ radius) ∘ reg n) ‖y‖) x‖^2 ≤ (deriv g (radius t))^2
  rw [radial_fderiv_norm hx ds.differentiableAt, ds.deriv, sq_abs]
  have hj := jac_bounds (reg_pos n s).le
  have hr : 0 ≤ s / t := div_nonneg (norm_nonneg _) (reg_pos n s).le
  have hr' : s/t ≤ 1 := (div_le_one (reg_pos n s)).mpr (reg_ge n (norm_nonneg x))
  have hmul := mul_le_one₀ hj.2 hr hr'
  have hsq := pow_le_pow_left₀ (mul_nonneg hj.1 hr) hmul 2
  calc
    _ = (deriv g (radius t))^2 * (jac t * (s/t))^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (by simpa using hsq)

set_option maxHeartbeats 800000 in
/-- Every ambient whole-space admissible constant controls every exterior radial profile in
the same differentiability class, including profiles with arbitrary boundary derivative. -/
theorem radial_bound_from_radial_tests {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ radialAdmissibleAt q Set.univ) {g : ℝ → ℝ} (hg : ContDiff ℝ q g)
    (hc : HasCompactSupport g) :
    (∫ x in exterior, (g ‖x‖)^4) ≤ C * den (∫ x in exterior, (g ‖x‖)^2)
      (∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2) := by
  have hg1 := hg.of_le hq
  have hm (n : ℕ) : (∫ x : Space, (g (smoothRadius n x))^4) ≤
      C * den (∫ x : Space, (g (smoothRadius n x))^2) (∫ x : Space, (deriv g (smoothRadius n x))^2) := by
    have h := hC.2 (fun x => g (smoothRadius n x)) (hg.comp (smoothRadius_smooth n q))
      (dominatedRadius_compact hc _ (smoothRadius_ge n)) (fun x _ y _ hxy => by simp only [smoothRadius, hxy])
    simp only [Measure.restrict_univ] at h
    refine h.trans <| mul_le_mul_of_nonneg_left ?_ hC.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (regularized_energy hg1 hc n)) 3) (Real.sqrt_nonneg _)
  have h4 := regularized_integrals (f := fun r => (g r)^4) (hg.continuous.pow 4)
    (hc.comp_left (g := fun t : ℝ => t^4) (by norm_num))
  have h2 := regularized_integrals (f := fun r => (g r)^2) (hg.continuous.pow 2)
    (hc.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have he := regularized_integrals (f := fun r => (deriv g r)^2) (hg1.continuous_deriv_one.pow 2)
    (hc.deriv.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hE : (∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2) =
      (∫ x in exterior, (deriv g ‖x‖)^2) := by
    apply setIntegral_congr_fun (measurableSet_lt measurable_const continuous_norm.measurable)
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; norm_num [exterior] at hx
    simp only [radial_fderiv_norm hx0 (hg1.differentiable one_ne_zero _), sq_abs]
  rw [hE]
  exact le_of_tendsto_of_tendsto' h4 (tendsto_const_nhds.mul
    ((Real.continuous_sqrt.continuousAt.tendsto.comp h2).mul ((Real.continuous_sqrt.continuousAt.tendsto.comp he).pow 3))) hm

theorem radial_bound {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ admissibleAt q Set.univ) {g : ℝ → ℝ} (hg : ContDiff ℝ q g)
    (hc : HasCompactSupport g) :
    (∫ x in exterior, (g ‖x‖)^4) ≤ C * den (∫ x in exterior, (g ‖x‖)^2)
      (∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2) :=
  radial_bound_from_radial_tests hq (admissibleAt_subset_radial _ _ hC) hg hc

end
end ExteriorRadial
#print axioms ExteriorRadial.radial_bound
