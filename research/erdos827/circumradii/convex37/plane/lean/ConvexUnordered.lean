import ConvexPentagonGeometry
import ExtremeOrderFive

/-! Every five vertices of a finite extreme-position plane set in general
position contain a four-point subset with pairwise distinct circumradii. -/

open Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace ConvexFivePlane

theorem unordered_five {X : Finset Plane} (card : X.card=5)
    (gp : InGeneralPosition (X:Set Plane))
    (extreme : ∀x∈X,x∉convexHull ℝ (↑(X.erase x):Set Plane)) :
    ∃Y⊆X,Y.card=4 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨p,inj,im,ccw⟩:=ConvexFiveOrder.ordered_five card gp extreme
  rw [←im] at gp ⊢
  exact rainbow_pentagon p inj gp ccw

theorem any_five {X S : Finset Plane} (sub : S⊆X) (card : S.card=5)
    (gp : InGeneralPosition (X:Set Plane))
    (extreme : ∀x∈X,x∉convexHull ℝ (↑(X.erase x):Set Plane)) :
    ∃Q⊆S,Q.card=4 ∧ HasDistinctCircumradii Q := by
  classical
  apply unordered_five card
  · constructor
    · intro a ha b hb c hc
      exact gp.1 (sub ha) (sub hb) (sub hc)
    · intro T hT
      exact gp.2 T (hT.trans (coe_subset.mpr sub))
  · intro x hx h
    apply extreme x (sub hx)
    exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase x sub)) h

end ConvexFivePlane
#print axioms ConvexFivePlane.unordered_five
#print axioms ConvexFivePlane.any_five
