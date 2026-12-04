import RadialAmbient
import WholeSpace

namespace ExteriorRadial
open Set MeasureTheory OMA.S_mo_117478

/-- Specialization to the project's smooth sharp constant. -/
theorem sharp_radial_bound {c : ℝ} (least : IsLeast (admissible Set.univ) c) {u : Space → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (radial : ∀ x ∈ exterior, ∀ y ∈ exterior, ‖x‖ = ‖y‖ → u x = u y) :
    (∫ x in exterior, (u x)^4) ≤ c * den (∫ x in exterior, (u x)^2)
      (∫ x in exterior, ‖fderiv ℝ u x‖^2) :=
  radial_ambient_bound (q := (⊤ : ℕ∞)) (by norm_cast) least.1 hu hc radial

/-- A finite positive sharp whole-space constant simultaneously controls all exterior
radial tests without any boundary condition. -/
theorem exists_positive_radial_bound : ∃ c : ℝ, 0 < c ∧ IsLeast (admissible Set.univ) c ∧
    ∀ u : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      (∀ x ∈ exterior, ∀ y ∈ exterior, ‖x‖ = ‖y‖ → u x = u y) →
      (∫ x in exterior, (u x)^4) ≤ c * den (∫ x in exterior, (u x)^2)
        (∫ x in exterior, ‖fderiv ℝ u x‖^2) := by
  obtain ⟨c,least⟩ := ExteriorWholeSpace.exists_least_admissible
  exact ⟨c, ExteriorWholeSpace.admissible_pos least.1, least, fun _ => sharp_radial_bound least⟩

end ExteriorRadial
#print axioms ExteriorRadial.sharp_radial_bound
#print axioms ExteriorRadial.exists_positive_radial_bound
