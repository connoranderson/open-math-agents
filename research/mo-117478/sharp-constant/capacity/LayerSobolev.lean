import CapacityInput

namespace ExteriorDistribution
open Set MeasureTheory OMA.S_mo_117478 ExteriorLevelMoments
open scoped ENNReal NNReal

/-- Integrated sharp relative isoperimetric inequality after applying coarea. -/
def IntegratedIsoperimetry : Prop := ∀ w : Space → ℝ, ContDiff ℝ 1 w →
    HasCompactSupport w → (∀ x, 0 ≤ w x) →
    (∫ t in Ioi 0, 2*Real.pi*(radius w t)^2) ≤ ∫ x in exterior, ‖fderiv ℝ w x‖

private theorem weighted_layercake {w : Space → ℝ} (hc : Continuous w)
    (hs : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x) :
    (∫ x, (w x)^(3/2:ℝ) ∂μ) =
      ∫ t in Ioi 0, ∫ x in {x | t < w x}, (w x)^(1/2:ℝ) ∂μ := by
  let f := fun x => (w x)^(1/2:ℝ)
  let d := fun x => ENNReal.ofReal (f x)
  have cf : Continuous f := (Real.continuous_rpow_const (by norm_num : 0≤(1/2:ℝ))).comp hc
  have dm : Measurable d := cf.measurable.ennreal_ofReal
  have fin {ν : Measure Space} : ∀ᵐ x ∂ν, d x < ∞ := .of_forall (fun _ => ENNReal.ofReal_lt_top)
  have reald (x) : (d x).toReal = f x := ENNReal.toReal_ofReal (Real.rpow_nonneg (hn x) _)
  have prod (x) : (d x).toReal • w x = (w x)^(3/2:ℝ) := by
    rw [reald,smul_eq_mul,show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add_one' (hn x) (by norm_num)]
  have vi : Integrable (fun x => (w x)^(3/2:ℝ)) μ :=
    (((Real.continuous_rpow_const (by norm_num : 0≤(3/2:ℝ))).comp hc).integrable_of_hasCompactSupport
      (hs.comp_left (g:=fun z : ℝ => z^(3/2:ℝ)) (by norm_num))).integrableOn
  have wi : Integrable w (μ.withDensity d) :=
    (integrable_withDensity_iff_integrable_smul' dm fin).mpr (by simpa only [prod] using vi)
  calc
    _ = ∫ x, w x ∂μ.withDensity d := by rw [integral_withDensity_eq_integral_toReal_smul dm fin]; simp only [prod]
    _ = _ := by
      rw [wi.integral_eq_integral_meas_lt (.of_forall hn)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      let s := {x | t < w x}
      have sm : MeasurableSet s := measurableSet_lt measurable_const hc.measurable
      calc
        (μ.withDensity d).real s = ∫ x in s, (1:ℝ) ∂μ.withDensity d := by simp
        _ = _ := by
          rw [setIntegral_withDensity_eq_setIntegral_toReal_smul dm fin _ sm]
          simp only [reald,smul_eq_mul,mul_one]
          rfl

private theorem area_integrable {w : Space → ℝ} {B : ℝ}
    (hf : FiniteProfile μ (fun x => |w x|) B) :
    IntegrableOn (fun t => 2*Real.pi*(radius w t)^2) (Ioi 0) := by
  let C := 2*Real.pi*(radius w 0)^2
  have hi : Integrable ((Ioc 0 B).indicator (fun _ : ℝ => C)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  apply hi.integrableOn.mono' (by exact (measurable_const.mul ((radius_anti hf).measurable.pow_const 2)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h : t ≤ B
  · rw [indicator_of_mem (show t ∈ Ioc 0 B from ⟨ht,h⟩)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_nonneg ..) (radius_anti hf (le_of_lt ht)) _) (by positivity)
  · have r : radius w t=0 := radius_zero_of_bound (fun x => (hf.bounded x).trans (le_of_not_ge h))
    simp [r,indicator_of_notMem (show t ∉ Ioc 0 B from fun m => h m.2)]

private theorem holder_level {w : Space → ℝ} (hc : Continuous w) (hs : HasCompactSupport w)
    (hn : ∀ x, 0 ≤ w x) {B : ℝ} (hf : FiniteProfile μ (fun x => |w x|) B) {t : ℝ} (ht : 0<t) :
    (∫ x in {x | t<w x}, (w x)^(1/2:ℝ) ∂μ) ≤
      (∫ x, (w x)^(3/2:ℝ) ∂μ)^(1/3:ℝ) * (mass w t)^(2/3:ℝ) := by
  let s := {x | t < w x}
  have sets : super (fun x => |w x|) (max 0 t) = s := by
    ext x
    simp [super,s,abs_of_nonneg (hn x),max_eq_right ht.le]
  have fs : μ s ≠ ∞ := measure_ne_top_of_subset (fun x (hx : t<w x) => ht.trans (by simpa [abs_of_nonneg (hn x)] using hx)) hf.finite
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using fs.lt_top⟩
  let f := fun x => (w x)^(1/2:ℝ)
  have cf : Continuous f := (Real.continuous_rpow_const (by norm_num : 0≤(1/2:ℝ))).comp hc
  have sf : HasCompactSupport f := hs.comp_left (g:=fun y : ℝ => y^(1/2:ℝ)) (by norm_num)
  have flp : MemLp f (ENNReal.ofReal 3) (μ.restrict s) :=
    (cf.memLp_of_hasCompactSupport sf (μ:=volume)).mono_measure ((Measure.restrict_le_self).trans Measure.restrict_le_self)
  have hpq : (3:ℝ).HolderConjugate (3/2) := by constructor <;> norm_num
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (f:=f) hpq
    (.of_forall fun x => Real.rpow_nonneg (hn x) (1/2:ℝ))
    (.of_forall fun _ => zero_le_one) flp (memLp_const (1:ℝ))
  have cub (x) : f x ^ (3:ℝ) = (w x)^(3/2:ℝ) := by
    unfold f
    rw [← Real.rpow_mul (hn x)]
    norm_num
  have vi : Integrable (fun x => (w x)^(3/2:ℝ)) μ :=
    (((Real.continuous_rpow_const (by norm_num : 0≤(3/2:ℝ))).comp hc).integrable_of_hasCompactSupport
      (hs.comp_left (g:=fun z : ℝ => z^(3/2:ℝ)) (by norm_num))).integrableOn
  have mon := setIntegral_le_integral (s:=s) vi (.of_forall (fun x => Real.rpow_nonneg (hn x) _))
  have ms : mass w t = μ.real s := by simp only [mass,sets]
  change (∫ x in s, f x ∂μ) ≤ _
  calc
    _ ≤ (∫ x in s, (w x)^(3/2:ℝ) ∂μ)^(1/3:ℝ) * (mass w t)^(2/3:ℝ) := by
      simpa only [cub,mul_one,Real.one_rpow,integral_const,smul_eq_mul,measureReal_restrict_apply_univ, ms,
        show (1/(3/2):ℝ)=2/3 by norm_num] using H
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (hn x) _)) mon (by norm_num))
      (Real.rpow_nonneg (mass_nonneg ..) _)

private lemma area_cube (w : Space → ℝ) (t : ℝ) :
    (2*Real.pi*(radius w t)^2)^3 = 18*Real.pi*(mass w t)^2 := by
  rw [← ball_mass w]
  unfold ExteriorGeometricSlab.ballMass
  ring

theorem relativeSobolev_of_integratedIsoperimetry (iso : IntegratedIsoperimetry) :
    RelativeSobolev := by
  intro w hw hs hn
  obtain ⟨B,hf⟩ := finiteProfile_abs_compact volume exterior hw.continuous hs
  let I := ∫ x, (w x)^(3/2:ℝ) ∂μ
  let E := ∫ x in exterior, ‖fderiv ℝ w x‖
  let k := (18*Real.pi)^(1/3:ℝ)
  have In : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (hn x) _
  have En : 0 ≤ E := integral_nonneg fun _ => norm_nonneg _
  have kn : 0 ≤ k := Real.rpow_nonneg (by positivity) _
  have k3 : k^3 = 18*Real.pi := by
    dsimp [k]
    rw [← Real.rpow_mul_natCast (by positivity : 0≤18*Real.pi)]
    norm_num
  have power {a : ℝ} (ha : 0≤a) : (a^(2/3:ℝ))^3 = a^2 := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have area (t : ℝ) : k*(mass w t)^(2/3:ℝ) = 2*Real.pi*(radius w t)^2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change (k*(mass w t)^(2/3:ℝ))^3 = (2*Real.pi*(radius w t)^2)^3
    rw [mul_pow,k3,power (mass_nonneg ..),area_cube]
  have comp : k*I ≤ I^(1/3:ℝ)*E := calc
    k*I = ∫ t in Ioi 0, k*(∫ x in {x | t<w x}, (w x)^(1/2:ℝ) ∂μ) := by
      rw [integral_const_mul,←weighted_layercake hw.continuous hs hn]
    _ ≤ ∫ t in Ioi 0, I^(1/3:ℝ)*(2*Real.pi*(radius w t)^2) := by
      apply integral_mono_of_nonneg (.of_forall fun t => mul_nonneg kn (integral_nonneg (fun x => Real.rpow_nonneg (hn x) _)))
        ((area_integrable hf).const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      calc
        _ ≤ k*(I^(1/3:ℝ)*(mass w t)^(2/3:ℝ)) :=
          mul_le_mul_of_nonneg_left (holder_level hw.continuous hs hn hf ht) kn
        _ = _ := by rw [←area]; ring
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (iso w hw hs hn) (Real.rpow_nonneg In _)
  change 18*Real.pi*I^2 ≤ E^3
  by_cases iz : I=0
  · simp [iz,pow_nonneg En]
  have rootPos : 0 < I^(1/3:ℝ) := Real.rpow_pos_of_pos (lt_of_le_of_ne In (Ne.symm iz)) _
  have factor : I^(1/3:ℝ)*I^(2/3:ℝ)=I := by
    rw [← Real.rpow_add_of_nonneg In (by norm_num) (by norm_num)]
    norm_num
  have rootLe : k*I^(2/3:ℝ) ≤ E := by
    apply le_of_mul_le_mul_left (a:=I^(1/3:ℝ)) _ rootPos
    calc
      _ = k*(I^(1/3:ℝ)*I^(2/3:ℝ)) := by ring
      _ = k*I := congrArg (k*·) factor
      _ ≤ _ := comp
  have finish := pow_le_pow_left₀ (mul_nonneg kn (Real.rpow_nonneg In (2/3:ℝ))) rootLe 3
  simpa only [mul_pow,k3,power In] using finish

end ExteriorDistribution
#print axioms ExteriorDistribution.relativeSobolev_of_integratedIsoperimetry

