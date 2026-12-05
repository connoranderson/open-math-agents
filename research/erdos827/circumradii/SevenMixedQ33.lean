import SevenMixedQuadratic
import SevenMixedInitial33

/-! The verified marked-label recurrence gives a point-multiplicity bound on every rectangular hyperbola. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine GPMagnitude
namespace SharpHyperbola.Mixed
theorem quadratic33 : QuadraticAt 33 5489 :=
  quadratic_of_parameter (yield_of_floor initial33 Signed.SevenMix.magnitude_seven)
end SharpHyperbola.Mixed
