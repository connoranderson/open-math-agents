import SevenMixedQuadratic
import SevenMixedInitial26

/-! The verified marked-label recurrence gives a point-multiplicity bound on every rectangular hyperbola. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine GPMagnitude
namespace SharpHyperbola.Mixed
theorem quadratic26 : QuadraticAt 26 1432 :=
  quadratic_of_parameter (yield_of_floor initial26 Signed.SevenMix.magnitude_seven)
end SharpHyperbola.Mixed
