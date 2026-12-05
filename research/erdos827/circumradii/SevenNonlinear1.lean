import SevenMixPerm
import SevenMixVectors
import SevenCollisionCosh

/-! Local log-weight comparisons used by the seven-magnitude proof. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c34920 (m : Model) : 0 < v3094 m → 0 < v2068 m → ¬ 0 < v2086 m → ¬ 0 < v3095 m → ¬ 0 < v3096 m → False := by
  intro h0 h1 h2 h3 h4
  have z0 : 0 < (-m.U 0 + m.U 2 - m.U 4 + m.U 5) := h0
  have z1 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h1
  have z2 : (-m.U 0 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h2
  have z3 : (m.U 0 + m.U 2 - m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h3
  have z4 : (-m.W 0 0 + m.W 2 2 - m.W 4 4 + m.W 5 5) ≤ 0 := le_of_not_gt h4
  have a0 : abs ((m.U 0 + m.U 0) + (m.U 4 + m.U 4)) < abs ((m.U 2 + m.U 2) + (m.U 5 + m.U 5)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 2 + m.U 2) + (m.U 5 + m.U 5)), neg_le_abs ((m.U 2 + m.U 2) + (m.U 5 + m.U 5))]
  have a1 : abs ((m.U 0 + m.U 0) - (m.U 4 + m.U 4)) ≤ abs ((m.U 2 + m.U 2) - (m.U 5 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 2 + m.U 2) - (m.U 5 + m.U 5)), neg_le_abs ((m.U 2 + m.U 2) - (m.U 5 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3, z4]

theorem c34921 (m : Model) : 0 < v3097 m → 0 < v2509 m → ¬ 0 < v2529 m → ¬ 0 < v3098 m → ¬ 0 < v3099 m → False := by
  intro h0 h1 h2 h3 h4
  have z0 : 0 < (-m.U 1 + m.U 2 - m.U 4 + m.U 6) := h0
  have z1 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h1
  have z2 : (m.U 1 - m.U 2 - m.U 4 + m.U 6) ≤ 0 := le_of_not_gt h2
  have z3 : (m.U 1 + m.U 2 - m.U 4 - m.U 6) ≤ 0 := le_of_not_gt h3
  have z4 : (m.W 1 1 - m.W 2 2 + m.W 4 4 - m.W 6 6) ≤ 0 := le_of_not_gt h4
  have a0 : abs ((m.U 6 + m.U 6) + (m.U 2 + m.U 2)) < abs ((m.U 4 + m.U 4) + (m.U 1 + m.U 1)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 4 + m.U 4) + (m.U 1 + m.U 1)), neg_le_abs ((m.U 4 + m.U 4) + (m.U 1 + m.U 1))]
  have a1 : abs ((m.U 6 + m.U 6) - (m.U 2 + m.U 2)) ≤ abs ((m.U 4 + m.U 4) - (m.U 1 + m.U 1)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 4 + m.U 4) - (m.U 1 + m.U 1)), neg_le_abs ((m.U 4 + m.U 4) - (m.U 1 + m.U 1))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3, z4]

theorem c35108 (m : Model) : 0 < v3161 m → 0 < v3160 m → ¬ 0 < v2049 m → ¬ 0 < v3155 m → ¬ 0 < v3162 m → False := by
  intro h0 h1 h2 h3 h4
  have z0 : 0 < (-m.U 0 - 3 * m.U 2 - m.U 3 - 2 * m.U 4 - m.U 6) := h0
  have z1 : 0 < (-m.U 0 + 3 * m.U 2 - m.U 3 - 2 * m.U 4 + m.U 6) := h1
  have z2 : (m.U 0 - m.U 2 - m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h2
  have z3 : (m.U 0 + m.U 2 - m.U 3 - m.U 6) ≤ 0 := le_of_not_gt h3
  have z4 : (m.W 0 4 - m.W 2 2 - m.W 2 6 + m.W 3 4) ≤ 0 := le_of_not_gt h4
  have a0 : abs ((m.U 2 + m.U 6) + (m.U 2 + m.U 2)) < abs ((m.U 3 + m.U 4) + (m.U 0 + m.U 4)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 3 + m.U 4) + (m.U 0 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 0 + m.U 4))]
  have a1 : abs ((m.U 2 + m.U 6) - (m.U 2 + m.U 2)) ≤ abs ((m.U 3 + m.U 4) - (m.U 0 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, z4, le_abs_self ((m.U 3 + m.U 4) - (m.U 0 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 0 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3, z4]

theorem c35203 (m : Model) : 0 < v2768 m → ¬ 0 < v2749 m → ¬ 0 < v2769 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 2 5 - m.W 3 4) := h0
  have z1 : (-m.U 2 - m.U 3 - m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 2 - m.U 3 - m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 5) + (m.U 2 + m.U 5)) ≤ abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 2 + m.U 5) - (m.U 2 + m.U 5)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c35204 (m : Model) : 0 < v2368 m → ¬ 0 < v2348 m → ¬ 0 < v2366 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 1 4 - m.W 2 3) := h0
  have z1 : (m.U 1 + m.U 2 + m.U 3 + m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 1 + m.U 2 + m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 1 + m.U 4) + (m.U 1 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 1 + m.U 4) - (m.U 1 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c35237 (m : Model) : 0 < v3221 m → 0 < v3145 m → ¬ 0 < v3225 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.U 2 + 2 * m.U 3 + m.U 4) := h0
  have z1 : 0 < (-m.U 2 + m.U 4) := h1
  have z2 : (-m.W 2 3 + m.W 3 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) < abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c35325 (m : Model) : 0 < v3235 m → ¬ 0 < v3233 m → ¬ 0 < v3234 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 1 4 - m.W 3 4) := h0
  have z1 : (m.U 1 - m.U 3) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 1 - m.U 3 - 2 * m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 1 + m.U 4) + (m.U 1 + m.U 4)) ≤ abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 1 + m.U 4) - (m.U 1 + m.U 4)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c35326 (m : Model) : 0 < v3238 m → ¬ 0 < v3236 m → ¬ 0 < v3237 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.W 2 3 + m.W 2 5) := h0
  have z1 : (m.U 3 - m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (2 * m.U 2 + m.U 3 + m.U 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 5) + (m.U 2 + m.U 5)) ≤ abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 2 + m.U 5) - (m.U 2 + m.U 5)) ≤ abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

end RectangularCircumradii.Signed.SevenMix
