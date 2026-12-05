import SevenMixPerm
import SevenMixVectors
import SevenCollisionCosh

/-! Local log-weight comparisons used by the seven-magnitude proof. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c62871 (m : Model) : 0 < v5155 m → ¬ 0 < v2957 m → ¬ 0 < v5152 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.W 2 3 + m.W 2 6) := h0
  have z1 : (m.U 3 - m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (2 * m.U 2 + m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 6) + (m.U 2 + m.U 6)) ≤ abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 2 + m.U 6) - (m.U 2 + m.U 6)) ≤ abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

end RectangularCircumradii.Signed.SevenMix
