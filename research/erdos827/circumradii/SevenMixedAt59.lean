import SevenMixedQ26
import SevenMixedPlanar

/-! Rainbow five-set multiplicity in an unrestricted planar configuration. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine
namespace SharpHyperbola.Mixed
theorem at59 {X : Finset Plane} (size : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    1432 ≤ (distinctFives X).card :=
  planar59_of_conic quadratic26 (by decide) size gp
end SharpHyperbola.Mixed
