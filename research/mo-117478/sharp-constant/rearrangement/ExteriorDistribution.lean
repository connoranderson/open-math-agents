import GeometricSlab
import ExteriorOrder
import LevelMoments

namespace ExteriorDistribution
open Set MeasureTheory OMA.S_mo_117478 ExteriorLevelMoments

noncomputable def μ : Measure Space := volume.restrict exterior
noncomputable def mass (u : Space → ℝ) (t : ℝ) : ℝ :=
  μ.real (super (fun x => |u x|) (max 0 t))
noncomputable def radius (u : Space → ℝ) (t : ℝ) : ℝ :=
  (3*mass u t/(2*Real.pi))^(1/3 : ℝ)
noncomputable def energy (u : Space → ℝ) (t : ℝ) : ℝ :=
  ∫ x in {y | |u y|≤t}, ‖fderiv ℝ u x‖^2 ∂μ

theorem mass_nonneg (u : Space → ℝ) (t : ℝ) : 0 ≤ mass u t := measureReal_nonneg
theorem radius_nonneg (u : Space → ℝ) (t : ℝ) : 0≤radius u t :=
  Real.rpow_nonneg (by apply div_nonneg _ (by positivity); exact mul_nonneg (by norm_num) (mass_nonneg u t)) _

theorem ball_mass (u : Space → ℝ) : ExteriorGeometricSlab.ballMass (radius u) = mass u := by
  funext t
  have base : 0≤3*mass u t/(2*Real.pi) := div_nonneg (mul_nonneg (by norm_num) (mass_nonneg _ _)) (by positivity)
  unfold ExteriorGeometricSlab.ballMass radius
  rw [← Real.rpow_mul_natCast base]
  norm_num

theorem radius_anti {u : Space → ℝ} {B : ℝ} (hf : FiniteProfile μ (fun x => |u x|) B) :
    Antitone (radius u) := by
  intro a b ab
  apply Real.rpow_le_rpow _ _ (by norm_num)
  · exact div_nonneg (mul_nonneg (by norm_num) (mass_nonneg _ _)) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact measureReal_mono (fun x hx => (max_le_max_left 0 ab).trans_lt hx)
      (measure_ne_top_of_subset (fun x hx => (le_max_left 0 a).trans_lt hx) hf.finite)

lemma energy_mono (u : Space → ℝ) (hi : Integrable (fun x => ‖fderiv ℝ u x‖^2) μ) :
    Monotone (energy u) := by
  intro a b ab
  exact setIntegral_mono_set hi.integrableOn (.of_forall fun x => sq_nonneg _)
    (.of_forall fun x hx => le_trans hx ab)

lemma energy_le (u : Space → ℝ) (hi : Integrable (fun x => ‖fderiv ℝ u x‖^2) μ) (t : ℝ) :
    energy u t ≤ ∫ x in exterior, ‖fderiv ℝ u x‖^2 :=
  setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)

theorem radius_zero_of_bound {u : Space → ℝ} {t : ℝ}
    (h : ∀ x, |u x|≤t) : radius u t=0 := by
  have e : super (fun x => |u x|) (max 0 t)=∅ := by
    ext x
    exact iff_false_intro fun hx => (not_lt_of_ge ((h x).trans (le_max_right 0 t))) hx
  simp [radius,mass,e]

/-- Differential form of the sharp relative isoperimetric/coarea input on each
positive level, with no smooth-level or density assumptions in the definition. -/
def LevelInequality (u : Space → ℝ) : Prop :=
  ∀ᵐ t : ℝ, 0<t → 0 < mass u t →
    (2*Real.pi*(radius u t)^2)^2 ≤ deriv (energy u) t * (-deriv (mass u) t)

lemma level_restrict {u : Space → ℝ} {B l h : ℝ} (hf : FiniteProfile μ (fun x => |u x|) B)
    (input : LevelInequality u) (lh : 0≤l) (rh : 0<radius u h) :
    ∀ᵐ t ∂volume.restrict (Icc l h),
      (2*Real.pi*(radius u t)^2)^2 ≤ deriv (energy u) t * (-deriv (ExteriorGeometricSlab.ballMass (radius u)) t) := by
  filter_upwards [ae_restrict_of_ae input,ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0),
    ae_restrict_mem (μ:=volume) measurableSet_Icc] with t hyp tn ht
  rw [ball_mass]
  have rpos := rh.trans_le (radius_anti hf ht.2)
  have mpos : 0 < mass u t := by
    rw [← ball_mass u]
    exact mul_pos (by positivity) (pow_pos rpos _)
  exact hyp (lt_of_le_of_ne (lh.trans ht.1) tn.symm) mpos

end ExteriorDistribution
#print axioms ExteriorDistribution.ball_mass
#print axioms ExteriorDistribution.level_restrict
