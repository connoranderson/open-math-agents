import OMAReductions.R_mo_117478_R1_H1_R1
import ExteriorDistribution
import ShellBudget
import StrictSuperlevel
import GeometricMoments
import TestClasses

/-! Finite concentric half-shells realize the exterior rearrangement conclusion from
the differential level inequality, without restrictions on the critical values. -/
namespace ExteriorRearrangement
open Set Filter MeasureTheory OMA.S_mo_117478 ExteriorDistribution ExteriorLevelMoments
open scoped Topology

private lemma strict_radius {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    {l h : ℝ} (hl : 0 ≤ l) (lh : l < h) (rh : 0 < radius u h) : radius u h < radius u l := by
  apply ExteriorStrictSuperlevel.shell_radius_drop hu hc (radius u) _ hl lh rh
  intro t ht
  have hm : volume.real (ExteriorStrictSuperlevel.superlevel u t) = mass u t := by
    unfold mass
    rw [max_eq_right ht]
    exact (congrArg ENNReal.toReal (ExteriorStrictSuperlevel.restricted_superlevel hu t)).symm
  exact hm.trans (congrFun (ball_mass u) t).symm

/-- A single smooth radial competitor, on a specified finite grid. -/
theorem finite_competitor {u : Space → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {B : ℝ} (hf : FiniteProfile μ (fun x => |u x|) B) (level : LevelInequality u)
    {δ K : ℝ} (hδ : 0 < δ) (hK : 1 < K) (N : ℕ) :
    ∃ F : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ x y : Space, ‖x‖ ≤ ‖y‖ → 0 ≤ F y ∧ F y ≤ F x) ∧
      ExteriorGeometricMoments.LayerBounds (ExteriorGeometricMoments.gridRadius μ (fun x => |u x|) δ) N δ F ∧
      (∫ x in half, ‖fderiv ℝ F x‖^2) ≤ K^2*(∫ x in exterior, ‖fderiv ℝ u x‖^2) := by
  have hi : Integrable (fun x => ‖fderiv ℝ u x‖^2) μ :=
    (ExteriorOrder.test_integrable le_rfl u hu hc).2.2.integrableOn
  have grid : (fun j : ℕ => radius u ((j:ℝ)*δ)) =
      ExteriorGeometricMoments.gridRadius μ (fun x => |u x|) δ := by
    funext j
    simp only [radius,mass,ExteriorGeometricMoments.gridRadius,ExteriorGeometricMoments.radiusOf,
      max_eq_right (show 0 ≤ (j:ℝ)*δ by positivity)]
  obtain ⟨F,sm,compact,radial,layers,eng⟩ := ExteriorGeometricSlab.finite_approximation
    (radius_anti hf) (energy_mono u hi) hδ hK N
    (fun j _ pos => strict_radius hu.continuous hc (by positivity) (by push_cast; nlinarith) pos)
    (fun _ _ pos => level_restrict hf level (by positivity) pos)
  refine ⟨F,sm,compact,radial,?_,eng.trans ?_⟩
  · rw [← grid]
    exact layers
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sub_le_self _ (integral_nonneg (fun x => sq_nonneg _))).trans (energy_le u hi _)

private noncomputable def step (B : ℝ) (n : ℕ) : ℝ := B/((n:ℝ)+1)
private noncomputable def loss (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)

private lemma step_pos {B : ℝ} (hB : 0<B) (n : ℕ) : 0 < step B n := by unfold step; positivity
private lemma loss_gt_one (n : ℕ) : 1 < loss n := by
  unfold loss
  exact lt_add_of_pos_right 1 (by positivity)
private lemma step_span (B : ℝ) (n : ℕ) : ((n+1:ℕ):ℝ)*step B n = B := by
  push_cast
  unfold step
  field_simp
private lemma step_lim (B : ℝ) : Tendsto (step B) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul B
  unfold step
  simpa [div_eq_mul_inv] using h
private lemma loss_lim : Tendsto loss atTop (𝓝 1) := by
  unfold loss
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

/-- The approximant is smooth for each compact C¹ input satisfying the level inequality. -/
theorem approximate {u : Space → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (level : LevelInequality u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      (∀ x y : Space, ‖x‖ ≤ ‖y‖ → 0 ≤ v y ∧ v y ≤ v x) ∧
      (∫ x in exterior, (u x)^4) ≤ (∫ x in half, (v x)^4)+ε ∧
      (∫ x in half, (v x)^2) ≤ (∫ x in exterior, (u x)^2)+ε ∧
      (∫ x in half, ‖fderiv ℝ v x‖^2) ≤ (∫ x in exterior, ‖fderiv ℝ u x‖^2)+ε := by
  obtain ⟨b,hb⟩ := finiteProfile_abs_compact volume exterior hu.continuous hc
  let B := max 1 b
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hf : FiniteProfile μ (fun x => |u x|) B :=
    ⟨hb.measurable,hb.nonneg,fun x => (hb.bounded x).trans (le_max_right _ _),hb.finite⟩
  choose F smooth compact radial bands energyBound using
    fun n : ℕ => finite_competitor hu hc hf level (step_pos hB n) (loss_gt_one n) (n+1)
  have lim (p : ℕ) (hp : p≠0) :
      Tendsto (fun n => ∫ x in half, (F n x)^p) atTop (𝓝 (∫ x in exterior, |u x|^p)) :=
    ExteriorGeometricMoments.grid_layer_tendsto hf hp (fun n => (step_pos hB n).le) (step_lim B)
      (step_span B) (fun n => (smooth n).continuous.measurable) bands
  have l4 : Tendsto (fun n => ∫ x in half, (F n x)^4) atTop (𝓝 (∫ x in exterior, (u x)^4)) := by
    simpa only [Even.pow_abs (by decide : Even 4)] using lim 4 (by decide)
  have l2 : Tendsto (fun n => ∫ x in half, (F n x)^2) atTop (𝓝 (∫ x in exterior, (u x)^2)) := by
    simpa only [Even.pow_abs (by decide : Even 2)] using lim 2 (by decide)
  let E := ∫ x in exterior, ‖fderiv ℝ u x‖^2
  have le' : Tendsto (fun n => (loss n)^2*E) atTop (𝓝 E) := by
    simpa only [one_pow,one_mul] using (loss_lim.pow 2).mul_const E
  have hi4 := l4.eventually_const_lt (by linarith : (∫ x in exterior, (u x)^4)-ε < _)
  have hi2 := l2.eventually_lt_const (by linarith : _ < (∫ x in exterior, (u x)^2)+ε)
  have hiE := le'.eventually_lt_const (by linarith : E < E+ε)
  obtain ⟨n,h4,h2,hE⟩ := (hi4.and (hi2.and hiE)).exists
  exact ⟨F n,smooth n,compact n,radial n,by linarith,h2.le,(energyBound n).trans hE.le⟩

/-- The exact H2 from the filed reduction. Its sole assumption is the differential
level inequality for compact C¹ tests on the exterior. -/
theorem h2_of_level (input : ∀ u : Space → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → LevelInequality u) :
    OMA.R_mo_117478_R1_H1_R1.H2 := by
  intro q hq u hu hc ε hε
  by_cases htop : q = ⊤
  · subst q
    have hz := analytic_compact_test_vanishes u hu hc
    subst u
    refine ⟨0,contDiff_const,HasCompactSupport.zero,fun _ _ _ => ⟨le_rfl,le_rfl⟩,?_⟩
    simp [hε.le]
  · lift q to ℕ∞ using htop
    obtain ⟨v,sm,compact,radial,m4,m2,en⟩ := approximate (hu.of_le hq) hc (input u (hu.of_le hq) hc) hε
    exact ⟨v,sm.of_le (by exact_mod_cast (le_top : q ≤ ⊤)),compact,radial,m4,m2,en⟩

end ExteriorRearrangement
#print axioms ExteriorRearrangement.finite_competitor
#print axioms ExteriorRearrangement.approximate
#print axioms ExteriorRearrangement.h2_of_level
