import SevenMixedQuadratic
import SevenMixedInitial15

/-! The verified marked-label recurrence gives a point-multiplicity bound on every rectangular hyperbola. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine GPMagnitude
namespace SharpHyperbola.Mixed
theorem quadratic15 : QuadraticAt 15 49 :=
  quadratic_of_parameter (yield_of_floor initial15 Signed.SevenMix.magnitude_seven)
end SharpHyperbola.Mixed
