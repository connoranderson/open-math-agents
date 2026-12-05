import SevenMixPerm
import SevenMixVectors
import SevenCollisionCosh

/-! Local log-weight comparisons used by the seven-magnitude proof. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c38680 (m : Model) : 0 < v1515 m → ¬ 0 < v3927 m → ¬ 0 < v3928 m → ¬ 0 < v3929 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 4 + m.U 5) := h0
  have z1 : (2 * m.U 1 - 2 * m.U 3 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (-2 * m.U 1 - 2 * m.U 3 - 3 * m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h2
  have z3 : (-2 * m.W 1 4 + m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 1 + m.U 4) + (m.U 1 + m.U 4)) ≤ abs ((m.U 3 + m.U 5) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 5) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 5) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 1 + m.U 4) - (m.U 1 + m.U 4)) < abs ((m.U 3 + m.U 5) - (m.U 3 + m.U 4)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 5) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 5) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0 a1.le (Or.inr a1)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c38773 (m : Model) : 0 < v3237 m → 0 < v1478 m → ¬ 0 < v3782 m → ¬ 0 < v3968 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (2 * m.U 2 + m.U 3 + m.U 5) := h0
  have z1 : 0 < (-m.U 2 + m.U 3) := h1
  have z2 : (m.U 2 - m.U 5) ≤ 0 := le_of_not_gt h2
  have z3 : (-m.W 2 2 + m.W 2 3 - m.W 2 5 + m.W 3 5) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 5)) < abs ((m.U 2 + m.U 3) + (m.U 3 + m.U 5)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 2 + m.U 3) + (m.U 3 + m.U 5)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 3 + m.U 5))]
  have a1 : abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 5)) ≤ abs ((m.U 2 + m.U 3) - (m.U 3 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 2 + m.U 3) - (m.U 3 + m.U 5)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 3 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c38774 (m : Model) : 0 < v3234 m → 0 < v1497 m → ¬ 0 < v3785 m → ¬ 0 < v3969 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 1 - m.U 3 - 2 * m.U 4) := h0
  have z1 : 0 < (-m.U 3 + m.U 4) := h1
  have z2 : (m.U 1 - m.U 4) ≤ 0 := le_of_not_gt h2
  have z3 : (m.W 1 3 - m.W 1 4 + m.W 3 4 - m.W 4 4) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 4 + m.U 4) + (m.U 1 + m.U 4)) < abs ((m.U 3 + m.U 4) + (m.U 1 + m.U 3)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 4) + (m.U 1 + m.U 3)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 1 + m.U 3))]
  have a1 : abs ((m.U 4 + m.U 4) - (m.U 1 + m.U 4)) ≤ abs ((m.U 3 + m.U 4) - (m.U 1 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 3 + m.U 4) - (m.U 1 + m.U 3)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 1 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c39287 (m : Model) : 0 < v4075 m → 0 < v4074 m → ¬ 0 < v2086 m → ¬ 0 < v3095 m → ¬ 0 < v4076 m → False := by
  intro h0 h1 h2 h3 h4
  have z0 : 0 < (m.U 0 + m.U 2 + 2 * m.U 3 + 3 * m.U 4 + m.U 5) := h0
  have z1 : 0 < (-m.U 0 + m.U 2 + 2 * m.U 3 - 3 * m.U 4 + m.U 5) := h1
  have z2 : (-m.U 0 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h2
  have z3 : (m.U 0 + m.U 2 - m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h3
  have z4 : (-m.W 0 4 + m.W 2 3 + m.W 3 5 - m.W 4 4) ≤ 0 := le_of_not_gt h4
  have a0 : abs ((m.U 0 + m.U 4) + (m.U 4 + m.U 4)) < abs ((m.U 2 + m.U 3) + (m.U 3 + m.U 5)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 2 + m.U 3) + (m.U 3 + m.U 5)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 3 + m.U 5))]
  have a1 : abs ((m.U 0 + m.U 4) - (m.U 4 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) - (m.U 3 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 2 + m.U 3) - (m.U 3 + m.U 5)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 3 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3, z4]

theorem c52960 (m : Model) : 0 < v2608 m → ¬ 0 < v2589 m → ¬ 0 < v2609 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 1 5 - m.W 3 4) := h0
  have z1 : (-m.U 1 - m.U 3 - m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 1 - m.U 3 - m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 1 + m.U 5) + (m.U 1 + m.U 5)) ≤ abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 1 + m.U 5) - (m.U 1 + m.U 5)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c52961 (m : Model) : 0 < v2408 m → ¬ 0 < v2388 m → ¬ 0 < v2406 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 1 5 - m.W 2 3) := h0
  have z1 : (m.U 1 + m.U 2 + m.U 3 + m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 1 + m.U 2 + m.U 3 - m.U 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 1 + m.U 5) + (m.U 1 + m.U 5)) ≤ abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 1 + m.U 5) - (m.U 1 + m.U 5)) ≤ abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c62520 (m : Model) : 0 < v5078 m → ¬ 0 < v4202 m → ¬ 0 < v5077 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 0 0 - m.W 5 6) := h0
  have z1 : (2 * m.U 0 - m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (-2 * m.U 0 - m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 0) + (m.U 0 + m.U 0)) ≤ abs ((m.U 5 + m.U 6) + (m.U 5 + m.U 6)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 5 + m.U 6) + (m.U 5 + m.U 6)), neg_le_abs ((m.U 5 + m.U 6) + (m.U 5 + m.U 6))]
  have a1 : abs ((m.U 0 + m.U 0) - (m.U 0 + m.U 0)) ≤ abs ((m.U 5 + m.U 6) - (m.U 5 + m.U 6)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 5 + m.U 6) - (m.U 5 + m.U 6)), neg_le_abs ((m.U 5 + m.U 6) - (m.U 5 + m.U 6))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c62521 (m : Model) : 0 < v5080 m → ¬ 0 < v4204 m → ¬ 0 < v5079 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.W 0 1 + m.W 6 6) := h0
  have z1 : (m.U 0 + m.U 1 - 2 * m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 0 + m.U 1 + 2 * m.U 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 6 + m.U 6) + (m.U 6 + m.U 6)) ≤ abs ((m.U 0 + m.U 1) + (m.U 0 + m.U 1)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 0 + m.U 1) + (m.U 0 + m.U 1)), neg_le_abs ((m.U 0 + m.U 1) + (m.U 0 + m.U 1))]
  have a1 : abs ((m.U 6 + m.U 6) - (m.U 6 + m.U 6)) ≤ abs ((m.U 0 + m.U 1) - (m.U 0 + m.U 1)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 0 + m.U 1) - (m.U 0 + m.U 1)), neg_le_abs ((m.U 0 + m.U 1) - (m.U 0 + m.U 1))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

end RectangularCircumradii.Signed.SevenMix
