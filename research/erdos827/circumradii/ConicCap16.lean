import ConicTwentyOne
import ThresholdConic

/-! The low-excess 37-point branch of Erdős problem 827. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii LinkWedges CircumradiusColour

namespace CircumradiusCycles
open Classical in
theorem cycleApex_count16 {X Q : Finset Plane} {rad : Finset Plane → ℝ}
    (gp : InGeneralPosition (X : Set Plane))
    (circles : ∀ T⊆X,T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q∈X.powersetCard 4)
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    (X.filter (cycleApex rad Q)).card≤16 :=
  ThresholdConic.cycleApex_count_of twenty_one_on_hyperbola (by decide : 5≤21)
    gp circles hQ bad
end CircumradiusCycles

namespace ErdosThirtySeven
theorem low_excess {X : Finset Plane} (hX : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (ex : excess X≤31968) : ∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y :=
  ThresholdConic.low_excess37_of twenty_one_on_hyperbola hX gp ex
end ErdosThirtySeven
