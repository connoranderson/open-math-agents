import SevenMixedQuadratic
import SevenMixedInitial25

/-! The verified marked-label recurrence gives a point-multiplicity bound on every rectangular hyperbola. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine GPMagnitude
namespace SharpHyperbola.Mixed
theorem quadratic25 : QuadraticAt 25 1143 :=
  quadratic_of_parameter (yield_of_floor initial25 Signed.SevenMix.magnitude_seven)
end SharpHyperbola.Mixed
