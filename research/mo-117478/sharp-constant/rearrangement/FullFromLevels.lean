import Rearrangement
import HalfSharpUpper
import LowerBound
import WholeSpaceOrder
import UpstreamTangent

open MeasureTheory OMA.S_mo_117478
namespace ExteriorDistribution

/-- The full exterior sharp-constant statement follows from the differential
relative isoperimetric inequality on positive levels. The tangent-limit proof
is the original formalizer's landed proof, used here verbatim. -/
theorem full_from_levels
    (levels : ∀ u : Space → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → LevelInequality u) :
    ∃ c : ℝ, IsLeast (admissible Set.univ) c ∧ IsLeast (admissible exterior) (2*c) := by
  refine OMA.R_mo_117478_R1.main ?_ OMA.solution ?_
  · apply OMA.R_mo_117478_R1_H1_R1.main _ (ExteriorRearrangement.h2_of_level levels)
    intro q hq
    obtain ⟨c,least⟩ := ExteriorWholeSpace.exists_least_admissibleAt hq
    exact ⟨c,least,ExteriorSmoothFold.half_upper hq least.1⟩
  · intro c least C ext r below
    exact ExteriorSharpness.lower_test (by simp) least ext below
end ExteriorDistribution
#print axioms ExteriorDistribution.full_from_levels
