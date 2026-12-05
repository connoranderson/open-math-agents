import FullFromLevels
import ThinLayer
import CapacityTransfer
import LayerSobolev

open MeasureTheory OMA.S_mo_117478
namespace ExteriorDistribution

theorem full_from_relative_sobolev (sob : RelativeSobolev) :
    ∃ c : ℝ, IsLeast (admissible Set.univ) c ∧ IsLeast (admissible exterior) (2*c) := by
  apply full_from_levels
  intro u hu hc
  obtain ⟨B,p⟩ := ExteriorLevelMoments.finiteProfile_abs_compact volume exterior hu.continuous hc
  have gradient := (ExteriorOrder.test_integrable (by rfl : (1 : WithTop ℕ∞) ≤ 1) u hu hc).2.2
  exact differential_of_layer p gradient.restrict
    (layerCapacity_of_cutBound hu hc (sobolev_cut sob hu.continuous hc))

/-- The integrated relative isoperimetric/coarea bound is sufficient for the
complete assertion, including existence, exterior admissibility and sharpness. -/
theorem full_from_integrated_isoperimetry (geom : IntegratedIsoperimetry) :
    ∃ c : ℝ, IsLeast (admissible Set.univ) c ∧ IsLeast (admissible exterior) (2*c) :=
  full_from_relative_sobolev (relativeSobolev_of_integratedIsoperimetry geom)

end ExteriorDistribution
#print axioms ExteriorDistribution.full_from_relative_sobolev
#print axioms ExteriorDistribution.full_from_integrated_isoperimetry
