import FiftyNineTransfer
import Erdos827Bound.JohnsonExpansion

/-! Every 59 points in general position contain five points with all ten
triangle circumradii distinct. -/

open Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace ErdosFiftyNine

theorem rainbow_fifty_nine (X : Finset Plane) (size : X.card=59)
    (gp : InGeneralPosition (X : Set Plane)) :
    ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y :=
  rainbow_of_nine_expansion (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg) X size gp

theorem n_five_le_fifty_nine : Erdos827.n 5 ≤ 59 := Erdos827.n_le rainbow_fifty_nine

end ErdosFiftyNine
