import SevenMixedQuadratic
import SevenMixedInitial27

/-! The verified marked-label recurrence gives a point-multiplicity bound on every rectangular hyperbola. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine GPMagnitude
namespace SharpHyperbola.Mixed
theorem quadratic27 : QuadraticAt 27 1779 :=
  quadratic_of_parameter (yield_of_floor initial27 Signed.SevenMix.magnitude_seven)
end SharpHyperbola.Mixed
