import MedianBound
import HalfSharpUpper

namespace ExteriorSmoothFold
open MeasureTheory OMA.S_mo_117478 ExteriorMedian ExteriorOrder ExteriorSharpness

theorem half_to_whole {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (ad : C ∈ admissibleAt q half) : C/2 ∈ admissibleAt q Set.univ := by
  refine ⟨div_nonneg ad.1 (by norm_num),?_⟩
  intro u hu hc
  simp only [MeasureTheory.setIntegral_univ]
  by_contra! fails
  let F := fun x => (u x)^4
  let M := fun x => (u x)^2
  let E := fun x => ‖fderiv ℝ u x‖^2
  obtain ⟨iF,iM,iE⟩ := test_integrable hq u hu hc
  have sE : HasCompactSupport E := (hc.fderiv ℝ).norm.comp_left (g:=fun t : ℝ => t^2) (by norm_num)
  obtain ⟨t,b,strict,_⟩ := favorable_side F M E iF iM iE sE
    (fun x => sq_nonneg _) (fun x => sq_nonneg _) (div_nonneg ad.1 (by norm_num)) fails
  let s := if b then right t else left t
  obtain ⟨v,hv,vc,v4,v2,ve⟩ := translated_test hq u hu hc t b
  change (∫ x in half,(v x)^4) = ∫ x in s,F x at v4
  change (∫ x in half,(v x)^2) = ∫ x in s,M x at v2
  change (∫ x in half,‖fderiv ℝ v x‖^2) = ∫ x in s,E x at ve
  have bound := ad.2 v hv vc
  rw [v2,ve,v4] at bound
  change 2*(C/2)*den (∫ x in s,M x) (∫ x in s,E x) < ∫ x in s,F x at strict
  rw [show 2*(C/2)=C by ring] at strict
  exact (not_lt_of_ge bound) strict

/-- Equality of the entire rescaled sets of constants, for arbitrary regularity q≥1. -/
theorem half_exact {q : WithTop ℕ∞} (hq : 1 ≤ q) (c : ℝ) :
    2*c ∈ admissibleAt q half ↔ c ∈ admissibleAt q Set.univ := by
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ)≠0)] using half_to_whole hq h
  · exact half_upper hq

theorem half_least {q : WithTop ℕ∞} (hq : 1 ≤ q) {c : ℝ}
    (least : IsLeast (admissibleAt q Set.univ) c) :
    IsLeast (admissibleAt q half) (2*c) := by
  refine ⟨half_upper hq least.1,fun C hC => ?_⟩
  linarith [least.2 (half_to_whole hq hC)]

end ExteriorSmoothFold
#print axioms ExteriorSmoothFold.half_exact
#print axioms ExteriorSmoothFold.half_least
