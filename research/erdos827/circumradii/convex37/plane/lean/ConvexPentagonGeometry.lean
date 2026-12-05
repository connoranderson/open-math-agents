import ConvexFivePlane
import ConvexChordLift

/-! A strictly counterclockwise pentagon in general position contains four
vertices whose four triangle circumradii are pairwise distinct. -/
open Finset Erdos827 RectangularCircumradii EuclideanGeometry

namespace ConvexFivePlane

theorem rainbow_pentagon (p : Fin 5→Plane) (inj : Function.Injective p)
    (gp : InGeneralPosition ((univ.image p : Finset Plane) : Set Plane))
    (ccw : ConvexChordLift.CCW (fun i=>toComplex (p i))) :
    ∃Y⊆univ.image p, Y.card=4 ∧ HasDistinctCircumradii Y := by
  let z:=fun i=>toComplex (p i)
  have zi : Function.Injective z:=toComplex.injective.comp inj
  exact rainbow_of_lift p inj gp (ConvexChordLift.angle z)
    (ConvexChordLift.symmetric z) (ConvexChordLift.phase zi) (ConvexChordLift.ordered zi ccw)

end ConvexFivePlane
#print axioms ConvexFivePlane.rainbow_pentagon
