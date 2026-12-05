import SevenMixPerm
import SevenMixVectors
import SevenCollisionCosh

/-! Local log-weight comparisons used by the seven-magnitude proof. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c35882 (m : Model) : 0 < v3499 m → 0 < v2963 m → ¬ 0 < v3500 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.U 1 + m.U 3 + 2 * m.U 4) := h0
  have z1 : 0 < (-m.U 1 + m.U 3) := h1
  have z2 : (-m.W 1 4 + m.W 3 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 1 + m.U 4) + (m.U 1 + m.U 4)) < abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 1 + m.U 4) - (m.U 1 + m.U 4)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c36726 (m : Model) : 0 < v3619 m → ¬ 0 < v3497 m → ¬ 0 < v3618 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 2 2 - m.W 3 5) := h0
  have z1 : (-2 * m.U 2 - m.U 3 - m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (2 * m.U 2 - m.U 3 - m.U 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 2)) ≤ abs ((m.U 3 + m.U 5) + (m.U 3 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 5) + (m.U 3 + m.U 5)), neg_le_abs ((m.U 3 + m.U 5) + (m.U 3 + m.U 5))]
  have a1 : abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 2)) ≤ abs ((m.U 3 + m.U 5) - (m.U 3 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 5) - (m.U 3 + m.U 5)), neg_le_abs ((m.U 3 + m.U 5) - (m.U 3 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c36727 (m : Model) : 0 < v3621 m → ¬ 0 < v3499 m → ¬ 0 < v3620 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.W 1 3 + m.W 4 4) := h0
  have z1 : (m.U 1 + m.U 3 + 2 * m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 1 + m.U 3 - 2 * m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 4 + m.U 4) + (m.U 4 + m.U 4)) ≤ abs ((m.U 1 + m.U 3) + (m.U 1 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 3) + (m.U 1 + m.U 3)), neg_le_abs ((m.U 1 + m.U 3) + (m.U 1 + m.U 3))]
  have a1 : abs ((m.U 4 + m.U 4) - (m.U 4 + m.U 4)) ≤ abs ((m.U 1 + m.U 3) - (m.U 1 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 3) - (m.U 1 + m.U 3)), neg_le_abs ((m.U 1 + m.U 3) - (m.U 1 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c36768 (m : Model) : 0 < v3226 m → ¬ 0 < v2948 m → ¬ 0 < v3223 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 2 3 - m.W 3 4) := h0
  have z1 : (m.U 2 - m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 2 - 2 * m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) ≤ abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c36769 (m : Model) : 0 < v3225 m → ¬ 0 < v2948 m → ¬ 0 < v3221 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.W 2 3 + m.W 3 4) := h0
  have z1 : (m.U 2 - m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 2 + 2 * m.U 3 + m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c37815 (m : Model) : 0 < v3784 m → ¬ 0 < v3782 m → ¬ 0 < v3783 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.W 2 2 + m.W 2 5) := h0
  have z1 : (m.U 2 - m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (3 * m.U 2 + m.U 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 5) + (m.U 2 + m.U 5)) ≤ abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 2)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 2) + (m.U 2 + m.U 2)), neg_le_abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 2))]
  have a1 : abs ((m.U 2 + m.U 5) - (m.U 2 + m.U 5)) ≤ abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 2)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 2) - (m.U 2 + m.U 2)), neg_le_abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 2))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c37816 (m : Model) : 0 < v3787 m → ¬ 0 < v3785 m → ¬ 0 < v3786 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 1 4 - m.W 4 4) := h0
  have z1 : (m.U 1 - m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 1 - 3 * m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 1 + m.U 4) + (m.U 1 + m.U 4)) ≤ abs ((m.U 4 + m.U 4) + (m.U 4 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 4 + m.U 4) + (m.U 4 + m.U 4)), neg_le_abs ((m.U 4 + m.U 4) + (m.U 4 + m.U 4))]
  have a1 : abs ((m.U 1 + m.U 4) - (m.U 1 + m.U 4)) ≤ abs ((m.U 4 + m.U 4) - (m.U 4 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 4 + m.U 4) - (m.U 4 + m.U 4)), neg_le_abs ((m.U 4 + m.U 4) - (m.U 4 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c38679 (m : Model) : 0 < v1458 m → ¬ 0 < v3924 m → ¬ 0 < v3925 m → ¬ 0 < v3926 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 1 + m.U 2) := h0
  have z1 : (m.U 1 - m.U 2 + 2 * m.U 3 - 2 * m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 1 + 3 * m.U 2 + 2 * m.U 3 + 2 * m.U 5) ≤ 0 := le_of_not_gt h2
  have z3 : (m.W 1 3 + m.W 2 3 - 2 * m.W 2 5) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 2 + m.U 5) + (m.U 2 + m.U 5)) ≤ abs ((m.U 1 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 1 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 1 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 2 + m.U 5) - (m.U 2 + m.U 5)) < abs ((m.U 1 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 1 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 1 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0 a1.le (Or.inr a1)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

end RectangularCircumradii.Signed.SevenMix
