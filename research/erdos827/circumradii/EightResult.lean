import EightR39

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem magnitude_eight : MagnitudeBound 8 := by
  intro x hp ord nu
  by_contra bad
  exact c108945 ⟨x,hp,ord,nu,bad⟩

open Erdos827 EuclideanGeometry in
theorem hyperbola_fifteen (T : Finset ℝ) (nz : ∀ t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (size : 15 ≤ T.card) :
    ∃ Y⊆T.image point, Y.card=5 ∧ HasDistinctCircumradii Y :=
  hyperbola_of_magnitudes magnitude_eight T nz gp size


end RectangularCircumradii.Signed.Eight
