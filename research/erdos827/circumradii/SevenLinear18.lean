import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c95744 (m : Model) : 0 < v3499 m → 0 < v3234 m → False := by
  intro h0 h1
  have a0 : 0 < (m.U 1 + m.U 3 + 2 * m.U 4) := h0
  have a1 : 0 < (-m.U 1 - m.U 3 - 2 * m.U 4) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1


end RectangularCircumradii.Signed.SevenMix
