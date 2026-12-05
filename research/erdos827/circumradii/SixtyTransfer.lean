import CycleApexCount
import CycleBadEdges
import Erdos827Bound.Sixty

/-! Connecting the finite sixty-point coloring statement to Euclidean circumradii. -/
namespace ErdosSixty
open Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour
open RectangularCircumradii

theorem geometric_transfer (X : Finset Plane) (hX : X.card=60) (gp : InGeneralPosition (X:Set Plane))
    (wedge : (¬ ∃ Y⊆X, Y.card=5 ∧ HasDistinctCircumradii Y) →
      20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+
      212*((samePairs rad X 4).card-(poor4 rad X).card)+15*(X.powersetCard 3).card) :
    ∃ Y⊆X, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  by_contra bad
  obtain ⟨Y,sub,card,rainbow⟩ := Erdos827Bound.rainbow60_of_wedge (CircumradiusColour.cap gp) hX (wedge bad)
  apply bad
  refine ⟨Y,sub,card,?_⟩
  intro T hT U hU t3 u3 ne r hTc hUc
  exact ne (rainbow T hT U hU t3 u3 ((rad_agrees gp (hT.trans sub) t3 hTc).trans
    (rad_agrees gp (hU.trans sub) u3 hUc).symm))

end ErdosSixty
