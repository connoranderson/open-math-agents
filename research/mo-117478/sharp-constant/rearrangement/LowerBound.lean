import MedianBound
import ExteriorOrder
import ExteriorCapOrder
import NegativeTest

namespace ExteriorSharpness
open MeasureTheory OMA.S_mo_117478 ExteriorOrder ExteriorMedian
open scoped Topology

/-- The sharpness test obtained by bisecting gradient energy. This theorem holds for
every test-function class of differentiability order at least one. -/
theorem lower_test {q : WithTop ℕ∞} (hq : 1 ≤ q) {c C r : ℝ}
    (least : IsLeast (admissibleAt q Set.univ) c)
    (ext : C∈admissibleAt q exterior) (below : r<c) :
    ∃ f m e : OMA.S_mo_117478.Space → ℝ,
    Integrable f ∧ Integrable m ∧ Integrable e ∧
    0 < den (∫ x in half, m x) (∫ x in half, e x) ∧
    (2*r)*den (∫ x in half, m x) (∫ x in half, e x) < (∫ x in half, f x) ∧
    ∀ n : ℕ, (∫ x in cap n, f x) ≤ C*den (∫ x in cap n, m x) (∫ x in cap n, e x) := by
  by_cases hr : r<0
  · exact ExteriorRescaling.negative_test ext.1 hr
  have nonnegative := le_of_not_gt hr
  have exists_test : ∃ u : OMA.S_mo_117478.Space→ℝ, ContDiff ℝ q u ∧ HasCompactSupport u ∧
      r*den (∫ x, (u x)^2) (∫ x, ‖fderiv ℝ u x‖^2) < ∫ x, (u x)^4 := by
    by_contra! none
    have admiss : r ∈ admissibleAt q Set.univ := by
      refine ⟨nonnegative,?_⟩
      simpa only [MeasureTheory.setIntegral_univ] using none
    exact (not_le_of_gt below) (least.2 admiss)
  obtain ⟨u,hu,hc,large⟩ := exists_test
  let F := fun x=> (u x)^4
  let M := fun x=> (u x)^2
  let E := fun x=> ‖fderiv ℝ u x‖^2
  obtain ⟨iF,iM,iE⟩ := test_integrable hq u hu hc
  have sE : HasCompactSupport E := ((hc.fderiv ℝ).norm).comp_left (g:=fun t : ℝ=>t^2) (by norm_num)
  have energyPos : 0 < ∫ x,E x := by
    have en : 0 ≤ ∫ x,E x := integral_nonneg fun x=>sq_nonneg _
    by_contra! bad
    have z : (∫ x,E x)=0 := le_antisymm bad en
    have admiss := least.1.2 u hu hc
    simp only [MeasureTheory.setIntegral_univ] at admiss
    change (∫ x,F x) ≤ c*den (∫ x,M x) (∫ x,E x) at admiss
    change r*den (∫ x,M x) (∫ x,E x) < ∫ x,F x at large
    simp [z,den] at admiss large
    linarith
  obtain ⟨t,b,select,part⟩ := favorable_side F M E iF iM iE sE
    (fun x=>sq_nonneg _) (fun x=>sq_nonneg _) nonnegative large
  let s := if b then right t else left t
  change 2*r*den (∫ x in s,M x) (∫ x in s,E x) < ∫ x in s,F x at select
  change (∫ x in s,E x) = (∫ x,E x)/2 at part
  obtain ⟨v,hv,vc,v4,v2,ve⟩ := translated_test hq u hu hc t b
  change (∫ x in half,(v x)^4) = ∫ x in s,F x at v4
  change (∫ x in half,(v x)^2) = ∫ x in s,M x at v2
  change (∫ x in half,‖fderiv ℝ v x‖^2) = ∫ x in s,E x at ve
  have D : 0 ≤ den (∫ x in s,M x) (∫ x in s,E x) := by unfold den; positivity
  have mPos := square_pos_of_fourth_pos hq u hu hc s
    ((mul_nonneg (mul_nonneg (by norm_num) nonnegative) D).trans_lt select)
  have ePos : 0 < ∫ x in s,E x := by linarith
  obtain ⟨j4,j2,jE⟩ := test_integrable hq v hv vc
  refine ⟨_,_,_,j4,j2,jE,?_,?_,fun n=>cap_bound hq ext n v hv vc⟩
  · rw [v2,ve]
    unfold den
    exact mul_pos (Real.sqrt_pos.mpr mPos) (pow_pos (Real.sqrt_pos.mpr ePos) 3)
  · simpa only [v2,ve,v4] using select

end ExteriorSharpness
#print axioms ExteriorSharpness.lower_test
