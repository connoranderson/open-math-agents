import ConicNineteen
import ThresholdConicGP

/-! Four outer vertices leave at most fourteen possible cycle apices under general position. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii LinkWedges

namespace CircumradiusCycles
open Classical in
theorem cycleApex_count14 {X Q : Finset Plane} {rad : Finset Plane → ℝ}
    (gp : InGeneralPosition (X : Set Plane))
    (circles : ∀ T⊆X,T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q∈X.powersetCard 4)
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    (X.filter (cycleApex rad Q)).card≤14 :=
  ThresholdConicGP.cycleApex_count_of ConicNineteen.nineteen_on_hyperbola (by decide : 5≤19)
    gp circles hQ bad
end CircumradiusCycles
