import FullFromGeometry
import CoareaProof

open MeasureTheory OMA.S_mo_117478
namespace ExteriorDistribution

/-- The bounded-open-set specialization of the relative isoperimetric
theorem of Choe, Ghomi and Ritoré implies the full sharp-constant result. -/
theorem full_from_relative_isoperimetry (iso : RelativeIsoperimetry) :
    ∃ c : ℝ, IsLeast (admissible Set.univ) c ∧ IsLeast (admissible exterior) (2*c) :=
  full_from_relative_sobolev (relativeSobolev_of_perimeter iso relative_coarea)
end ExteriorDistribution
#print axioms ExteriorDistribution.full_from_relative_isoperimetry
