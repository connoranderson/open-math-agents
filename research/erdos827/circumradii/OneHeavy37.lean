import ConicCap16
import Erdos827Bound.OneHeavy

/-! The original 37-point branch with at most one heavy radius at each apex. -/
open Erdos827 EuclideanGeometry RectangularCircumradii
namespace ErdosThirtySeven

theorem rainbow_of_one_heavy {X : Finset Plane} (size : X.card=37)
    (gp : InGeneralPosition (X:Set Plane))
    (uniqueHeavy : ∀ a∈X, ∀ r s : ℝ, 13≤(fanPairs X a r).card →
      13≤(fanPairs X a s).card → r=s) :
    ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y :=
  low_excess size gp (excess_of_one_heavy size gp uniqueHeavy)

end ErdosThirtySeven
