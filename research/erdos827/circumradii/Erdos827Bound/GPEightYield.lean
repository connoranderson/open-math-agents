import Erdos827Bound.ColorwiseYield
import Erdos827Bound.HeavySpread
import GPEightTransfer

/-! Unconditional bounds from the signed eight-magnitude certificate. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
namespace GPMagnitude

theorem signed_eight : Eight := fun T => Signed.GPEight.rainbow_of_eight_magnitudes (T:=T)

theorem at_25_on_conic : QuadraticAt 25 800 := eight_hundred signed_eight

theorem at_59 {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    1054 ≤ (distinctFives X).card := FanStability.one_thousand_fifty_four_of_eight signed_eight sz gp

theorem at_60 {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    4200 ≤ (distinctFives X).card := at_60_of_eight signed_eight sz gp

theorem at_37 {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    6914412+2647*ErdosThirtySeven.deficiency X ≤ 145*ErdosThirtySeven.excess X ∧
      57 ≤ ErdosThirtySeven.heavyCount X := at_37_of_eight signed_eight sz gp bad

theorem heavy_apices_at_37 {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    (∃a∈X,3 ≤ (ErdosThirtySeven.heavyAt X a).card) ∨
      20 ≤ (X.filter (fun a => 2 ≤ (ErdosThirtySeven.heavyAt X a).card)).card :=
  ErdosThirtySeven.spread_of_heavy sz (at_37 sz gp bad).2

end GPMagnitude
