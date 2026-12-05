import SevenMixedYield
import SevenMixResult

/-! Thirteen general-position points on the rectangular hyperbola contain at least sixteen rainbow fives. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
namespace SharpHyperbola.Mixed
theorem thirteen (T : Finset ℝ) (nz : ∀t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (size : 13≤T.card) : 16≤(distinctFives (T.image point)).card :=
  mixed13 Signed.SevenMix.magnitude_seven T nz gp size
end SharpHyperbola.Mixed
