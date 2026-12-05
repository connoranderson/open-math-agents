import SevenRup44

/-! Definitions for the seven-parameter comparison. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem magnitude_seven : MagnitudeBound 7 := by
  intro x hp ord nu
  by_contra bad
  exact c157586 ⟨x,hp,ord,nu,bad⟩

open Erdos827 EuclideanGeometry in
theorem hyperbola_thirteen (T : Finset ℝ) (nz : ∀ t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (size : 13 ≤ T.card) :
    ∃ Y⊆T.image point, Y.card=5 ∧ HasDistinctCircumradii Y :=
  hyperbola_of_magnitudes magnitude_seven T nz gp size


end RectangularCircumradii.Signed.SevenMix
