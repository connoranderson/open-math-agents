import ExteriorOrder

namespace ExteriorRadial
open Set MeasureTheory OMA.S_mo_117478 ExteriorOrder

def radialOn (s : Set Space) (u : Space → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖x‖ = ‖y‖ → u x = u y

def radialAdmissibleAt (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0 ≤ C ∧
  ∀ u : Space → ℝ, ContDiff ℝ q u → HasCompactSupport u → radialOn s u →
    (∫ x in s, (u x)^4) ≤ C * den (∫ x in s, (u x)^2) (∫ x in s, ‖fderiv ℝ u x‖^2)}

lemma admissibleAt_subset_radial (q : WithTop ℕ∞) (s : Set Space) :
    admissibleAt q s ⊆ radialAdmissibleAt q s :=
  fun _ h => ⟨h.1,fun u hu hc _ => h.2 u hu hc⟩

end ExteriorRadial
