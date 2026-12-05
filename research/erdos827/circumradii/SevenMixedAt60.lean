import SevenMixedQ33
import SevenMixedPlanar

/-! Rainbow five-set multiplicity in an unrestricted planar configuration. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine
namespace SharpHyperbola.Mixed
theorem at60 {X : Finset Plane} (size : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    5489 ≤ (distinctFives X).card :=
  planar60_of_conic quadratic33 (by decide) size gp
end SharpHyperbola.Mixed
