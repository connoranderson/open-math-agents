import CapacityInput
import SmoothTransition
open Set MeasureTheory Filter OMA.S_mo_117478
open scoped Topology

namespace ExteriorDistribution

private lemma deriv_zero_below {S : ℝ → ℝ} (ds : Differentiable ℝ S)
    (zero : ∀ x ≤ 0, S x=0) {t : ℝ} (ht : t≤0) : deriv S t=0 := by
  rw [← (ds t).derivWithin (uniqueDiffWithinAt_Iic t)]
  rw [derivWithin_congr (s:=Iic t) (f:=fun _ => (0:ℝ))
    (fun x hx => zero x ((show x≤t from hx).trans ht)) (zero t ht)]
  simp

/-- One-sided cutoff that is zero even at its lower threshold. Thus the
limit represents strict superlevels whether or not a fixed level has atoms. -/
theorem coarea_cutoff {w : Space → ℝ} (dw : ContDiff ℝ 1 w) (cw : HasCompactSupport w)
    {t d K : ℝ} (tp : 0≤t) (dp : 0<d) (Kp : 1<K) :
    ∃ W : Space → ℝ, ContDiff ℝ 1 W ∧ HasCompactSupport W ∧
      (∀ x, 0≤W x ∧ W x≤1) ∧ (∀ x, w x≤t → W x=0) ∧
      (∀ x, t+d≤w x → W x=1) ∧ (∀ x, ‖fderiv ℝ W x‖ ≤ (K/d)*
        ({y | t<w y ∧ w y≤t+d}:Set Space).indicator (fun y => ‖fderiv ℝ w y‖) x) := by
  classical
  obtain ⟨S,hs,mono,zero,one,cap⟩ := ExteriorSmoothTransition.exists_step Kp
  let F := fun v : ℝ => S ((v-t)/d)
  have fs : ContDiff ℝ 1 F := (hs.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).div_const _)
  have sz (q : ℝ) : 0≤S q := by
    rw [← zero (min q 0) (min_le_right _ _)]
    exact mono (min_le_left _ _)
  have so (q : ℝ) : S q≤1 := by
    rw [← one (max q 1) (le_max_right _ _)]
    exact mono (le_max_left _ _)
  have lo (v : ℝ) (hv : v≤t) : F v=0 := zero _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) dp.le)
  have hi (v : ℝ) (hv : t+d≤v) : F v=1 := one _ ((le_div_iff₀ dp).mpr (by linarith))
  refine ⟨F ∘ w,fs.comp dw,cw.comp_left (lo 0 tp),fun x => ⟨sz _,so _⟩,fun x hx => lo _ hx,fun x hx => hi _ hx,?_⟩
  intro x
  let q := (w x-t)/d
  have ds := hs.differentiable (by simp)
  have DF : HasDerivAt F (deriv S q * (1/d)) (w x) :=
    (ds q).hasDerivAt.comp (w x) (((hasDerivAt_id _).sub_const t).div_const d)
  rw [(DF.comp_hasFDerivAt x ((dw.differentiable one_ne_zero) x).hasFDerivAt).fderiv,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cap q).1 (by positivity))]
  by_cases hb : x ∈ ({y | t<w y ∧ w y≤t+d}:Set Space)
  · rw [indicator_of_mem hb]
    exact mul_le_mul_of_nonneg_right (by simpa only [div_eq_mul_inv,one_mul] using
      (div_le_div_of_nonneg_right (cap q).2 dp.le)) (norm_nonneg _)
  · rw [indicator_of_notMem hb,mul_zero]
    have D : deriv S q=0 := by
      by_cases small : w x≤t
      · exact deriv_zero_below ds zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr small) dp.le)
      · have h : t+d<w x := lt_of_not_ge (fun h => hb ⟨lt_of_not_ge small,h⟩)
        have qpos : 1<q := (lt_div_iff₀ dp).mpr (by linarith)
        have const : S =ᶠ[𝓝 q] (fun _ => (1:ℝ)) := by
          filter_upwards [lt_mem_nhds qpos] with v hv using one _ hv.le
        rw [const.deriv_eq]; simp
    simp [D]

end ExteriorDistribution
#print axioms ExteriorDistribution.coarea_cutoff
