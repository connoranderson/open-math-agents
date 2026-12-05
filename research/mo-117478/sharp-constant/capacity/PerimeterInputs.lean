import LayerSobolev

/-!
# Relative perimeter and the two geometric inputs

For the complement of the closed unit ball in three dimensions, the relative
isoperimetric profile is bounded below by that of a half-space. Choe, Ghomi
and Ritoré, *Calc. Var.* 29 (2007), Section 2 and Theorems 5.1 and 5.3,
give the variational perimeter definition and bounded finite-perimeter result.
https://doi.org/10.1007/s00526-006-0027-z

The second input is the upper-bound direction of the BV coarea formula on
an open set, specialized to restrictions of nonnegative compactly supported
C¹ functions. See Evans and Gariepy, *Measure Theory and Fine Properties of
Functions* (1992), Section 5.5, Theorem 1. Infinite individual level
perimeters are allowed throughout.
-/
namespace ExteriorDistribution
open Set MeasureTheory OMA.S_mo_117478 ExteriorLevelMoments
open scoped ENNReal

/-- De Giorgi perimeter in an open set U, tested by C¹ fields compactly
supported inside U. The divergence is the trace of the Fréchet derivative.
Taking positive parts does not affect the supremum since zero is a test. -/
noncomputable def relativePerimeter (U E : Set Space) : ℝ≥0∞ :=
  ⨆ v : {f : Space → Space // ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ ∀ x, ‖f x‖ ≤ 1},
    ENNReal.ofReal (∫ x in E ∩ U, LinearMap.trace ℝ Space (fderiv ℝ v.val x).toLinearMap)

/-- The free surface area of a half ball enclosing the prescribed volume. -/
noncomputable def halfBallArea (v : ℝ) : ℝ :=
  2*Real.pi*((3*v/(2*Real.pi))^(1/3:ℝ))^2

/-- Exterior isoperimetry is required only for bounded open finite-perimeter
competitors. Contact with the obstacle boundary is permitted. -/
def RelativeIsoperimetry : Prop := ∀ E : Set Space, IsOpen E → Bornology.IsBounded E →
    E ⊆ exterior → relativePerimeter exterior E ≠ ∞ →
    ENNReal.ofReal (halfBallArea (volume.real E)) ≤ relativePerimeter exterior E

/-- Relative coarea upper bound for compact C¹ tests, using strict
superlevels. The lower Lebesgue integral allows infinite level perimeters. -/
def RelativeCoarea : Prop := ∀ w : Space → ℝ, ContDiff ℝ 1 w → HasCompactSupport w →
    (∀ x, 0 ≤ w x) →
    (∫⁻ t in Ioi 0, relativePerimeter exterior (exterior ∩ {x | t < w x})) ≤
      ENNReal.ofReal (∫ x in exterior, ‖fderiv ℝ w x‖)

theorem integratedIsoperimetry_of_perimeter (iso : RelativeIsoperimetry) (coarea : RelativeCoarea) :
    IntegratedIsoperimetry := by
  intro w hw hs hn
  have extOpen : IsOpen exterior := isOpen_lt continuous_const continuous_norm
  have lower {t : ℝ} (ht : 0<t) :
      ENNReal.ofReal (2*Real.pi*(radius w t)^2) ≤
        relativePerimeter exterior (exterior ∩ {x | t < w x}) := by
    let E := exterior ∩ {x | t < w x}
    have op : IsOpen E := extOpen.inter (isOpen_lt continuous_const hw.continuous)
    have bd : Bornology.IsBounded E := hs.isBounded.subset (fun x hx =>
      subset_tsupport w ((ht.trans hx.2).ne'))
    have agree : mass w t = volume.real E := by
      have es : super (fun x => |w x|) (max 0 t) = {x | t < w x} := by
        ext x
        simp [super,abs_of_nonneg (hn x),max_eq_right ht.le]
      rw [mass,es,μ,measureReal_restrict_apply (isOpen_lt continuous_const hw.continuous).measurableSet]
      simp [E,inter_comm]
    change ENNReal.ofReal (halfBallArea (mass w t)) ≤ relativePerimeter exterior E
    rw [agree]
    by_cases inf : relativePerimeter exterior E = ∞
    · simp [inf]
    · exact iso E op bd inter_subset_left inf
  have compare := calc
    (∫⁻ t in Ioi 0, ENNReal.ofReal (2*Real.pi*(radius w t)^2)) ≤
        ∫⁻ t in Ioi 0, relativePerimeter exterior (exterior ∩ {x | t < w x}) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using lower ht
    _ ≤ _ := coarea w hw hs hn
  obtain ⟨B,hf⟩ := finiteProfile_abs_compact volume exterior hw.continuous hs
  calc
    _ = (∫⁻ t in Ioi 0, ENNReal.ofReal (2*Real.pi*(radius w t)^2)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
        ((measurable_const.mul ((radius_anti hf).measurable.pow_const 2)).aestronglyMeasurable)
    _ ≤ _ := by
      simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top compare

theorem relativeSobolev_of_perimeter (iso : RelativeIsoperimetry) (coarea : RelativeCoarea) :
    RelativeSobolev :=
  relativeSobolev_of_integratedIsoperimetry (integratedIsoperimetry_of_perimeter iso coarea)

end ExteriorDistribution
#print axioms ExteriorDistribution.integratedIsoperimetry_of_perimeter
#print axioms ExteriorDistribution.relativeSobolev_of_perimeter
