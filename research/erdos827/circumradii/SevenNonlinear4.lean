import SevenMixPerm
import SevenMixVectors
import SevenCollisionCosh

/-! Local log-weight comparisons used by the seven-magnitude proof. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c62565 (m : Model) : 0 < v1532 m → ¬ 0 < v5085 m → ¬ 0 < v5086 m → ¬ 0 < v5087 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 5 + m.U 6) := h0
  have z1 : (4 * m.U 2 - 2 * m.U 3 - m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (-4 * m.U 2 - 2 * m.U 3 - m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h2
  have z3 : (-2 * m.W 2 2 + m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 2)) ≤ abs ((m.U 3 + m.U 6) + (m.U 3 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 6) + (m.U 3 + m.U 5)), neg_le_abs ((m.U 3 + m.U 6) + (m.U 3 + m.U 5))]
  have a1 : abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 2)) < abs ((m.U 3 + m.U 6) - (m.U 3 + m.U 5)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 6) - (m.U 3 + m.U 5)), neg_le_abs ((m.U 3 + m.U 6) - (m.U 3 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0 a1.le (Or.inr a1)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c62580 (m : Model) : 0 < v5077 m → 0 < v1532 m → ¬ 0 < v5094 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-2 * m.U 0 - m.U 5 - m.U 6) := h0
  have z1 : 0 < (-m.U 5 + m.U 6) := h1
  have z2 : (m.W 0 5 - m.W 0 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 6) + (m.U 0 + m.U 6)) < abs ((m.U 0 + m.U 5) + (m.U 0 + m.U 5)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 0 + m.U 5) + (m.U 0 + m.U 5)), neg_le_abs ((m.U 0 + m.U 5) + (m.U 0 + m.U 5))]
  have a1 : abs ((m.U 0 + m.U 6) - (m.U 0 + m.U 6)) ≤ abs ((m.U 0 + m.U 5) - (m.U 0 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 0 + m.U 5) - (m.U 0 + m.U 5)), neg_le_abs ((m.U 0 + m.U 5) - (m.U 0 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c62581 (m : Model) : 0 < v5079 m → 0 < v1437 m → ¬ 0 < v5095 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.U 0 + m.U 1 + 2 * m.U 6) := h0
  have z1 : 0 < (-m.U 0 + m.U 1) := h1
  have z2 : (-m.W 0 6 + m.W 1 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 6) + (m.U 0 + m.U 6)) < abs ((m.U 1 + m.U 6) + (m.U 1 + m.U 6)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 6) + (m.U 1 + m.U 6)), neg_le_abs ((m.U 1 + m.U 6) + (m.U 1 + m.U 6))]
  have a1 : abs ((m.U 0 + m.U 6) - (m.U 0 + m.U 6)) ≤ abs ((m.U 1 + m.U 6) - (m.U 1 + m.U 6)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 6) - (m.U 1 + m.U 6)), neg_le_abs ((m.U 1 + m.U 6) - (m.U 1 + m.U 6))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c62778 (m : Model) : 0 < v1928 m → ¬ 0 < v1909 m → ¬ 0 < v1929 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 0 6 - m.W 1 5) := h0
  have z1 : (-m.U 0 - m.U 1 - m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 0 - m.U 1 - m.U 5 + m.U 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 6) + (m.U 0 + m.U 6)) ≤ abs ((m.U 1 + m.U 5) + (m.U 1 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 5) + (m.U 1 + m.U 5)), neg_le_abs ((m.U 1 + m.U 5) + (m.U 1 + m.U 5))]
  have a1 : abs ((m.U 0 + m.U 6) - (m.U 0 + m.U 6)) ≤ abs ((m.U 1 + m.U 5) - (m.U 1 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 5) - (m.U 1 + m.U 5)), neg_le_abs ((m.U 1 + m.U 5) - (m.U 1 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c62779 (m : Model) : 0 < v1928 m → ¬ 0 < v1908 m → ¬ 0 < v1926 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 0 6 - m.W 1 5) := h0
  have z1 : (m.U 0 + m.U 1 + m.U 5 + m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 0 + m.U 1 + m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 6) + (m.U 0 + m.U 6)) ≤ abs ((m.U 1 + m.U 5) + (m.U 1 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 5) + (m.U 1 + m.U 5)), neg_le_abs ((m.U 1 + m.U 5) + (m.U 1 + m.U 5))]
  have a1 : abs ((m.U 0 + m.U 6) - (m.U 0 + m.U 6)) ≤ abs ((m.U 1 + m.U 5) - (m.U 1 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 5) - (m.U 1 + m.U 5)), neg_le_abs ((m.U 1 + m.U 5) - (m.U 1 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c62860 (m : Model) : 0 < v5150 m → 0 < v1497 m → ¬ 0 < v3559 m → ¬ 0 < v5151 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 0 - m.U 3 - 2 * m.U 4) := h0
  have z1 : 0 < (-m.U 3 + m.U 4) := h1
  have z2 : (m.U 0 - m.U 4) ≤ 0 := le_of_not_gt h2
  have z3 : (m.W 0 3 - m.W 0 4 + m.W 3 4 - m.W 4 4) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 0 + m.U 4) + (m.U 4 + m.U 4)) < abs ((m.U 0 + m.U 3) + (m.U 3 + m.U 4)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 0 + m.U 3) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 0 + m.U 3) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 0 + m.U 4) - (m.U 4 + m.U 4)) ≤ abs ((m.U 0 + m.U 3) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 0 + m.U 3) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 0 + m.U 3) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c62861 (m : Model) : 0 < v5152 m → 0 < v1478 m → ¬ 0 < v3562 m → ¬ 0 < v5153 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (2 * m.U 2 + m.U 3 + m.U 6) := h0
  have z1 : 0 < (-m.U 2 + m.U 3) := h1
  have z2 : (m.U 2 - m.U 6) ≤ 0 := le_of_not_gt h2
  have z3 : (-m.W 2 2 + m.W 2 3 - m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 2 + m.U 6) + (m.U 2 + m.U 2)) < abs ((m.U 3 + m.U 6) + (m.U 2 + m.U 3)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 6) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 3 + m.U 6) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 2 + m.U 6) - (m.U 2 + m.U 2)) ≤ abs ((m.U 3 + m.U 6) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 6) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 3 + m.U 6) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c62870 (m : Model) : 0 < v5154 m → ¬ 0 < v2953 m → ¬ 0 < v5150 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 0 4 - m.W 3 4) := h0
  have z1 : (m.U 0 - m.U 3) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 0 - m.U 3 - 2 * m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 4) + (m.U 0 + m.U 4)) ≤ abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 0 + m.U 4) - (m.U 0 + m.U 4)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

end RectangularCircumradii.Signed.SevenMix
