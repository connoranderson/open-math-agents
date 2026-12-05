import EightResult
import ThirteenSelection

/-! Thirteen hyperbola points with at least eight distinct squared parameters contain a rainbow five. -/
open Erdos827 EuclideanGeometry
namespace RectangularCircumradii.Signed.Eight

theorem hyperbola_thirteen_eight {T : Finset ℝ} (nz : ∀ t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane))
    (size : 13≤T.card) (mag : 8≤(ConicSigns.squares T).card) :
    ∃ Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y :=
  thirteen_if_eight magnitude_eight nz gp size mag

end RectangularCircumradii.Signed.Eight
