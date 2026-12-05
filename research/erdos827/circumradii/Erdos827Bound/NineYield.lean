import Erdos827Bound.ConicTradeoff
import Erdos827Bound.NarrowFrontier
import NineResult

/-! Unconditional multiplicities from the nine-magnitude theorem and
necessary excess constraints on a putative 37-point counterexample. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine

namespace ConicExtent
theorem at_59 {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    368 ≤ (distinctFives X).card := three_hundred_sixty_eight_at_59 Signed.Nine.magnitude_nine sz gp

theorem at_60 {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    1365 ≤ (distinctFives X).card := thirteen_hundred_sixty_five_at_60 Signed.Nine.magnitude_nine sz gp

theorem at_37 {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    211087701+88906*ErdosThirtySeven.deficiency X ≤ 4785*ErdosThirtySeven.excess X ∧
      53 ≤ ErdosThirtySeven.heavyCount X :=
  ErdosThirtySeven.expensive_of_seventeen (ErdosThirtySeven.conic_seventeen Signed.Nine.magnitude_nine) sz gp bad

end ConicExtent
