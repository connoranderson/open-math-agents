import OMAReductions.R_mo_350545_R1

open Filter Topology Polynomial
namespace OMA.S_mo_350545

theorem exclude_critical_halfplane (p : ℝ[X]) (hp : 0 < p.natDegree) (z : ℂ)
    (hz : z ≠ 0) (hr : aeval z p ≠ 0)
    (hi : ∀ᶠ w in 𝓝 z, 0 ≤ (w * aeval w p.derivative / aeval w p).im) :
    aeval z p.derivative ≠ 0 := by
  intro h
  let f := fun w : ℂ => w * aeval w p.derivative / aeval w p
  have hf : AnalyticAt ℂ f z :=
    (analyticAt_id.mul (analyticAt_id.aeval_polynomial p.derivative)).div
      (analyticAt_id.aeval_polynomial p) hr
  have hzero : f z = 0 := by simp [f,h]
  rcases hf.eventually_constant_or_nhds_le_map_nhds with hc|ho
  · have hnr : ∀ᶠ w in 𝓝 z, aeval w p ≠ 0 :=
      ((analyticAt_id (𝕜 := ℂ)).aeval_polynomial p).continuousAt.eventually_ne hr
    have hw : ∀ᶠ w in 𝓝 z, w ≠ 0 := eventually_ne_nhds hz
    have hn : p.derivative.rootSet ℂ ∈ 𝓝 z := by
      filter_upwards [hc,hnr,hw] with w hfw hwr hwz
      rw [hzero] at hfw
      apply (mem_rootSet_of_ne (derivative_ne_zero.mpr hp.ne')).mpr
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hfw).resolve_right hwr)).resolve_left hwz
    exact (infinite_of_mem_nhds z hn) (p.derivative.rootSet_finite ℂ)
  · rw [hzero] at ho
    have hn : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 (0 : ℂ) := ho hi
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hn
    have hb : -(ε/2 : ℝ) * Complex.I ∈ Metric.ball (0:ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      simp [abs_of_pos hε]
      linarith
    have hc := he hb
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.neg_re,
      Complex.ofReal_re,Complex.I_im, mul_one, Complex.neg_im,
      Complex.ofReal_im, neg_zero, Complex.I_re, zero_mul, add_zero] at hc
    linarith

end OMA.S_mo_350545

theorem OMA.solution : OMA.R_mo_350545_R1.H2 := OMA.S_mo_350545.exclude_critical_halfplane
