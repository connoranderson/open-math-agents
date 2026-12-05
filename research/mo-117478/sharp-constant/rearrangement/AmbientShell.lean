import SmoothShell
import FoldMoments
import RadialEnergy

open Set MeasureTheory Filter OMA.S_mo_117478
open scoped Topology Interval
namespace ExteriorSmoothShell

/-- Polar integration on the positive half-space, with the exact angular coefficient. -/
theorem half_polar (g : ℝ → ℝ) (hg : Integrable (fun x : Space => g ‖x‖)) :
    (∫ x in half, g ‖x‖) = (2*Real.pi)*∫ r in Ioi 0, r^2*g r := by
  let R := ExteriorSmoothFold.reflection
  have dm : R ⁻¹' half = ExteriorMedian.left 0 := by
    ext x
    change (0 < ExteriorSmoothFold.reflection x 0) ↔ x 0 < 0
    simp [ExteriorSmoothFold.reflection_coord]
  have eq : (∫ x in ExteriorMedian.left 0, g ‖x‖) = ∫ x in half,g ‖x‖ := by
    rw [← dm]
    simpa only [R.norm_map] using R.measurePreserving.setIntegral_preimage_emb
      R.toHomeomorph.measurableEmbedding (fun x => g ‖x‖) half
  have sp := ExteriorMedian.split_integral hg 0
  change (∫ x in ExteriorMedian.left 0,g ‖x‖)+(∫ x in half,g ‖x‖)=_ at sp
  rw [eq,integral_fun_norm_addHaar volume g] at sp
  have v : volume.real (Metric.ball (0:Space) 1) = Real.pi*4/3 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
  simp [Space,nsmul_eq_mul,smul_eq_mul,v] at sp
  linarith

variable {a b K : ℝ} {S : ℝ → ℝ}
private lemma der_off {r : ℝ} (ha : 0<a) (ab : a<b) (zero : ∀ t ≤ 0, S t=0)
    (one : ∀ t ≥ 1, S t=1) (off : r ∉ Icc a b) : deriv (profile S a b) r=0 := by
  by_cases h : r<a
  · have he : profile S a b =ᶠ[𝓝 r] (fun _ => (1:ℝ)) := by
      filter_upwards [gt_mem_nhds h] with t ht using core ha ab one ht.le
    rw [he.deriv_eq]; simp
  · have hi : b<r := lt_of_not_ge (fun h' => off ⟨le_of_not_gt h,h'⟩)
    have he : profile S a b =ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
      filter_upwards [lt_mem_nhds hi] with t ht using outside ha ab zero ht.le
    rw [he.deriv_eq]; simp

/-- An increasing transition in reciprocal radius gives a smooth, compact,
radially nonincreasing three-dimensional test with controlled half-space energy. -/
theorem ambient_condenser (ha : 0<a) (ab : a<b) (hK : 1<K) :
    ∃ f : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ x, ‖x‖≤a → f x=1) ∧ (∀ x, b≤‖x‖ → f x=0) ∧
      (∀ x y : Space, ‖x‖≤‖y‖ → 0 ≤ f y ∧ f y ≤ f x) ∧
      (∫ x in half, ‖fderiv ℝ f x‖^2) ≤ (2*Real.pi)*K^2/(a⁻¹-b⁻¹) := by
  obtain ⟨S,hs,mono,zero,one,bound⟩ := ExteriorSmoothTransition.exists_step hK
  let g := profile S a b
  let f : Space → ℝ := fun x => g ‖x‖
  have gs : ContDiff ℝ (⊤ : ℕ∞) g := smooth ha ab hs one
  have fs : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x=0
    · subst x
      apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
      have n : ‖(0:Space)‖ < a := by simpa using ha
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const n] with y hy using core ha ab one hy.le
    · exact gs.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have fc : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Space) b)
    intro x hx
    exact outside ha ab zero (by simpa using (not_le.mp (by simpa using hx : ¬ ‖x‖≤b)).le)
  refine ⟨f,fs,fc,fun x hx => core ha ab one hx, fun x hx => outside ha ab zero hx,?_,?_⟩
  · intro x y h
    have dec := decreasing ha ab mono one
    refine ⟨?_,dec h⟩
    have z := outside ha ab zero (le_max_right ‖y‖ b)
    simpa only [z] using dec (le_max_left ‖y‖ b)
  · have gd := gs.differentiable (by simp)
    let w := fun r => (deriv g r)^2
    have support : HasCompactSupport (fun x : Space => w ‖x‖) := by
      apply HasCompactSupport.intro (isCompact_closedBall (0:Space) b)
      intro x hx
      have out : ‖x‖ ∉ Icc a b := fun h => hx (by simpa using h.2)
      simp [w,g,der_off ha ab zero one out]
    have integ : Integrable (fun x : Space => w ‖x‖) :=
      (((gs.continuous_deriv (by simp)).pow 2).comp continuous_norm).integrable_of_hasCompactSupport support
    have eq : (∫ x in half, ‖fderiv ℝ f x‖^2) = ∫ x in half,w ‖x‖ := by
      apply setIntegral_congr_fun (measurableSet_lt measurable_const ExteriorMedian.coordinate.measurable)
      intro x hx
      have hn : x≠0 := by rintro rfl; simp at hx
      simp [f,w,ExteriorRadial.radial_fderiv_norm hn (gd _)]
    rw [eq,half_polar w integ]
    have cut : (∫ r in Icc a b, r^2*w r) = ∫ r in Ioi 0, r^2*w r := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (show Icc a b ⊆ Ioi 0 from fun r hr => ha.trans_le hr.1)
      intro r hr
      simp [w,g,der_off ha ab zero one hr.2]
    rw [← cut,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ab.le]
    calc
      _ ≤ (2*Real.pi)*(K^2/(a⁻¹-b⁻¹)) := mul_le_mul_of_nonneg_left (energy ha ab hs one bound) (by positivity)
      _ = _ := by ring
end ExteriorSmoothShell
#print axioms ExteriorSmoothShell.ambient_condenser
