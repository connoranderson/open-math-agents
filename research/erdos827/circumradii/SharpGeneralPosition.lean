import SevenMixResult
import SevenSharpBridge

/-! Exact thresholds for rectangular hyperbolas in general position and for
positive squared parameters having no unit product on four distinct labels. -/
namespace SharpHyperbola

theorem least_general_position_threshold : IsLeast {n | ThresholdConicGP.Bound n} 13 :=
  curve_least RectangularCircumradii.Signed.SevenMix.magnitude_seven

theorem least_nonunit_magnitude_threshold :
    IsLeast {n | RectangularCircumradii.Signed.MagnitudeBound n} 7 :=
  magnitude_least RectangularCircumradii.Signed.SevenMix.magnitude_seven

end SharpHyperbola
