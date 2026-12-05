import OMAStatements.S_mo_117478
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory OMA.S_mo_117478
namespace ExteriorIntegrationByParts

private noncomputable abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev coord (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem trace_coordinates (L : Space →L[ℝ] Space) :
    LinearMap.trace ℝ Space L.toLinearMap = ∑ i, coord i (L (basis i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ basis.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

private theorem pairing_coordinates (A : Space →L[ℝ] ℝ) (z : Space) :
    A z = ∑ i, A (basis i) * coord i z := by
  calc
    A z = A (∑ i, basis.repr z i • basis i) := congrArg A (basis.sum_repr z).symm
    _ = _ := by simp [smul_eq_mul,mul_comm,coord]

private theorem comp_deriv {X : Space → Space} (dx : ContDiff ℝ 1 X) (i : Fin 3) (x : Space) :
    fderiv ℝ (coord i ∘ X) x = (coord i).comp (fderiv ℝ X x) :=
  ((coord i).hasFDerivAt.comp x ((dx.differentiable (by simp)) x).hasFDerivAt).fderiv

private theorem compact_coord {X : Space → Space} (cx : HasCompactSupport X) (i : Fin 3) :
    HasCompactSupport (coord i ∘ X) := cx.comp_left (map_zero _)

private theorem compact_partial {X : Space → Space} (cx : HasCompactSupport X) (i : Fin 3) :
    HasCompactSupport (fun x => coord i (fderiv ℝ X x (basis i))) :=
  (cx.fderiv_apply ℝ (basis i)).comp_left (map_zero _)

private theorem cont_partial {X : Space → Space} (dx : ContDiff ℝ 1 X) (i : Fin 3) :
    Continuous (fun x => coord i (fderiv ℝ X x (basis i))) :=
  (coord i).continuous.comp ((dx.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem trace_integrable {X : Space → Space} (dx : ContDiff ℝ 1 X) (cx : HasCompactSupport X) :
    Integrable (fun x => LinearMap.trace ℝ Space (fderiv ℝ X x).toLinearMap) := by
  simp_rw [trace_coordinates]
  exact integrable_finsetSum (μ := volume) Finset.univ fun i _ => (cont_partial dx i).integrable_of_hasCompactSupport (μ := volume) (compact_partial cx i)

theorem trace_integrable_exterior {X : Space → Space} (dx : ContDiff ℝ 1 X) (cx : HasCompactSupport X) :
    Integrable (fun x => LinearMap.trace ℝ Space (fderiv ℝ X x).toLinearMap) (volume.restrict exterior) :=
  (trace_integrable dx cx).integrableOn

theorem integral_mul_trace {W : Space → ℝ} {X : Space → Space} (dw : ContDiff ℝ 1 W)
    (dx : ContDiff ℝ 1 X) (cx : HasCompactSupport X) :
    (∫ x, W x * LinearMap.trace ℝ Space (fderiv ℝ X x).toLinearMap) =
    -(∫ x, fderiv ℝ W x (X x)) := by
  have ip (i : Fin 3) : Integrable (fun x => W x * coord i (fderiv ℝ X x (basis i))) :=
    (dw.continuous.mul (cont_partial dx i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (compact_partial cx i))
  have iq (i : Fin 3) : Integrable (fun x => fderiv ℝ W x (basis i) * coord i (X x)) :=
    (((dw.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      ((coord i).continuous.comp dx.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (compact_coord cx i))
  have ibp (i : Fin 3) :
      (∫ x, W x * coord i (fderiv ℝ X x (basis i))) = -(∫ x, fderiv ℝ W x (basis i) * coord i (X x)) := by
    have ig : Integrable (fun x => W x * (coord i ∘ X) x) :=
      (dw.continuous.mul ((coord i).continuous.comp dx.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left (compact_coord cx i))
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := W) (g := coord i ∘ X) (v := basis i) (iq i)
      (by simpa only [comp_deriv dx, ContinuousLinearMap.comp_apply] using ip i) ig
      (fun x _ => (dw.differentiable (by simp)) x)
      (fun x _ => (coord i).differentiableAt.comp x ((dx.differentiable (by simp)) x))
    simpa only [comp_deriv dx, ContinuousLinearMap.comp_apply,Function.comp_apply] using h
  simp_rw [trace_coordinates, Finset.mul_sum, pairing_coordinates (fderiv ℝ W _) (X _)]
  rw [integral_finsetSum _ (fun i _ => ip i),integral_finsetSum _ (fun i _ => iq i)]
  simp_rw [ibp, Finset.sum_neg_distrib]

theorem exterior_integral_mul_trace {W : Space → ℝ} {X : Space → Space} (dw : ContDiff ℝ 1 W)
    (dx : ContDiff ℝ 1 X) (cx : HasCompactSupport X) (sub : tsupport X ⊆ exterior) :
    (∫ x in exterior, W x * LinearMap.trace ℝ Space (fderiv ℝ X x).toLinearMap) =
    -(∫ x in exterior, fderiv ℝ W x (X x)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ (fun h => hx (sub h))]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (fun h => hx (sub h))])]
  exact integral_mul_trace dw dx cx

theorem exterior_integral_mul_trace_le {W : Space → ℝ} {X : Space → Space}
    (dw : ContDiff ℝ 1 W) (cw : HasCompactSupport W) (dx : ContDiff ℝ 1 X)
    (cx : HasCompactSupport X) (sub : tsupport X ⊆ exterior) (unit : ∀ x, ‖X x‖ ≤ 1) :
    (∫ x in exterior, W x * LinearMap.trace ℝ Space (fderiv ℝ X x).toLinearMap) ≤
      ∫ x in exterior, ‖fderiv ℝ W x‖ := by
  rw [exterior_integral_mul_trace dw dx cx sub, ←integral_neg]
  have cc : Continuous (fun x => fderiv ℝ W x (X x)) :=
    (dw.continuous_fderiv (by norm_num)).clm_apply dx.continuous
  have cp : HasCompactSupport (fun x => fderiv ℝ W x (X x)) := by
    apply cx.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport X
    contrapose! hx
    simp [Function.notMem_support.mp hx]
  apply integral_mono (cc.integrable_of_hasCompactSupport (μ := volume) cp).integrableOn.neg
    ((dw.continuous_fderiv (by norm_num)).norm.integrable_of_hasCompactSupport (μ := volume)
      (cw.fderiv ℝ).norm).integrableOn
  intro x
  calc
    -(fderiv ℝ W x (X x)) ≤ ‖fderiv ℝ W x (X x)‖ := neg_le_abs _
    _ ≤ ‖fderiv ℝ W x‖ * ‖X x‖ := (fderiv ℝ W x).le_opNorm _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (unit x) (norm_nonneg (fderiv ℝ W x))

end ExteriorIntegrationByParts
#print axioms ExteriorIntegrationByParts.trace_integrable_exterior
#print axioms ExteriorIntegrationByParts.exterior_integral_mul_trace
#print axioms ExteriorIntegrationByParts.exterior_integral_mul_trace_le
