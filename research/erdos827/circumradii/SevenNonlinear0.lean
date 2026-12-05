import SevenMixPerm
import SevenMixVectors
import SevenCollisionCosh

/-! Local log-weight comparisons used by the seven-magnitude proof. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c34740 (m : Model) : 0 < v2955 m → 0 < v1515 m → m.v 41 = m.v 181 → ¬ 0 < v2206 m → ¬ 0 < v2953 m → ¬ 0 < v2954 m → ¬ 0 < v2956 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have z0 : 0 < (m.U 4 + m.U 5) := h0
  have z1 : 0 < (-m.U 4 + m.U 5) := h1
  have z3 : (-m.U 0 + m.U 3 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h3
  have z4 : (m.U 0 - m.U 3) ≤ 0 := le_of_not_gt h4
  have z5 : (m.U 0 + m.U 3) ≤ 0 := le_of_not_gt h5
  have z6 : (-m.U 0 - m.U 3 - m.U 4 - m.U 5 - 2 * m.U 6) ≤ 0 := le_of_not_gt h6
  have a0 : abs (m.U 3) ≤ abs (m.U 0) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z3, z4, z5, z6, le_abs_self (m.U 0), neg_le_abs (m.U 0)]
  have a1 : abs (m.U 4) < abs (m.U 5) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z3, z4, z5, z6, le_abs_self (m.U 5), neg_le_abs (m.U 5)]
  have a2 : abs (m.U 6 + m.U 3 + m.U 4) ≤ abs (m.U 6 + m.U 0 + m.U 5) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z3, z4, z5, z6, le_abs_self (m.U 6 + m.U 0 + m.U 5), neg_le_abs (m.U 6 + m.U 0 + m.U 5)]
  have e := (perm605 m).symm.trans (h2.trans (perm634 m))
  have he := SevenLogWeights.shared_cosh (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) e
  change Real.cosh (m.U 6 + m.U 0 + m.U 5) + Real.cosh (m.U 0) + Real.cosh (m.U 5) = Real.cosh (m.U 6 + m.U 3 + m.U 4) + Real.cosh (m.U 3) + Real.cosh (m.U 4) at he
  have out := SevenLogWeights.cosh_triple_lt a0 a1.le a2 (Or.inr (Or.inl a1))
  linarith only [he,out]

theorem c34741 (m : Model) : 0 < v2959 m → 0 < v1458 m → m.v 13 = m.v 17 → ¬ 0 < v2449 m → ¬ 0 < v2957 m → ¬ 0 < v2958 m → ¬ 0 < v2960 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have z0 : 0 < (-m.U 1 - m.U 2) := h0
  have z1 : 0 < (-m.U 1 + m.U 2) := h1
  have z3 : (m.U 1 - m.U 2 - m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h3
  have z4 : (m.U 3 - m.U 6) ≤ 0 := le_of_not_gt h4
  have z5 : (-m.U 3 - m.U 6) ≤ 0 := le_of_not_gt h5
  have z6 : (2 * m.U 0 + m.U 1 + m.U 2 + m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h6
  have a0 : abs (m.U 3) ≤ abs (m.U 6) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z3, z4, z5, z6, le_abs_self (m.U 6), neg_le_abs (m.U 6)]
  have a1 : abs (m.U 2) < abs (m.U 1) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z3, z4, z5, z6, le_abs_self (m.U 1), neg_le_abs (m.U 1)]
  have a2 : abs (m.U 0 + m.U 3 + m.U 2) ≤ abs (m.U 0 + m.U 6 + m.U 1) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z3, z4, z5, z6, le_abs_self (m.U 0 + m.U 6 + m.U 1), neg_le_abs (m.U 0 + m.U 6 + m.U 1)]
  have e := (perm061 m).symm.trans (h2.trans (perm032 m))
  have he := SevenLogWeights.shared_cosh (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 2) e
  change Real.cosh (m.U 0 + m.U 6 + m.U 1) + Real.cosh (m.U 6) + Real.cosh (m.U 1) = Real.cosh (m.U 0 + m.U 3 + m.U 2) + Real.cosh (m.U 3) + Real.cosh (m.U 2) at he
  have out := SevenLogWeights.cosh_triple_lt a0 a1.le a2 (Or.inr (Or.inl a1))
  linarith only [he,out]

theorem c34756 (m : Model) : 0 < v1478 m → ¬ 0 < v2975 m → ¬ 0 < v2976 m → ¬ 0 < v2977 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 2 + m.U 3) := h0
  have z1 : (m.U 2 + m.U 3 - 2 * m.U 5) ≤ 0 := le_of_not_gt h1
  have z2 : (5 * m.U 2 + m.U 3 + 2 * m.U 5) ≤ 0 := le_of_not_gt h2
  have z3 : (m.W 2 2 + m.W 2 3 - 2 * m.W 2 5) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 2 + m.U 5) + (m.U 2 + m.U 5)) ≤ abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 2 + m.U 2) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 2) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 2 + m.U 5) - (m.U 2 + m.U 5)) < abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 3)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 2 + m.U 2) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 2) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0 a1.le (Or.inr a1)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c34757 (m : Model) : 0 < v1497 m → ¬ 0 < v2978 m → ¬ 0 < v2979 m → ¬ 0 < v2980 m → False := by
  intro h0 h1 h2 h3
  have z0 : 0 < (-m.U 3 + m.U 4) := h0
  have z1 : (2 * m.U 1 - m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (-2 * m.U 1 - m.U 3 - 5 * m.U 4) ≤ 0 := le_of_not_gt h2
  have z3 : (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) ≤ 0 := le_of_not_gt h3
  have a0 : abs ((m.U 1 + m.U 4) + (m.U 1 + m.U 4)) ≤ abs ((m.U 4 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 4 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 4 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 1 + m.U 4) - (m.U 1 + m.U 4)) < abs ((m.U 4 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, z3, le_abs_self ((m.U 4 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 4 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0 a1.le (Or.inr a1)
  simp only [norm] at out
  linarith only [out, z0, z1, z2, z3]

theorem c34824 (m : Model) : 0 < v3035 m → 0 < v3034 m → ¬ 0 < v3036 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.U 0 + m.U 5) := h0
  have z1 : 0 < (-m.U 0 + m.U 5) := h1
  have z2 : (-m.W 0 0 + m.W 5 5) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 0) + (m.U 0 + m.U 0)) < abs ((m.U 5 + m.U 5) + (m.U 5 + m.U 5)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 5 + m.U 5) + (m.U 5 + m.U 5)), neg_le_abs ((m.U 5 + m.U 5) + (m.U 5 + m.U 5))]
  have a1 : abs ((m.U 0 + m.U 0) - (m.U 0 + m.U 0)) ≤ abs ((m.U 5 + m.U 5) - (m.U 5 + m.U 5)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 5 + m.U 5) - (m.U 5 + m.U 5)), neg_le_abs ((m.U 5 + m.U 5) - (m.U 5 + m.U 5))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c34825 (m : Model) : 0 < v3038 m → 0 < v3037 m → ¬ 0 < v3039 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (-m.U 1 - m.U 6) := h0
  have z1 : 0 < (-m.U 1 + m.U 6) := h1
  have z2 : (m.W 1 1 - m.W 6 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 6 + m.U 6) + (m.U 6 + m.U 6)) < abs ((m.U 1 + m.U 1) + (m.U 1 + m.U 1)) := by
    rw [abs_lt]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 1) + (m.U 1 + m.U 1)), neg_le_abs ((m.U 1 + m.U 1) + (m.U 1 + m.U 1))]
  have a1 : abs ((m.U 6 + m.U 6) - (m.U 6 + m.U 6)) ≤ abs ((m.U 1 + m.U 1) - (m.U 1 + m.U 1)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 1 + m.U 1) - (m.U 1 + m.U 1)), neg_le_abs ((m.U 1 + m.U 1) - (m.U 1 + m.U 1))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_lt a0.le a1 (Or.inl a0)
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c34846 (m : Model) : 0 < v1968 m → ¬ 0 < v1948 m → ¬ 0 < v1966 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 0 4 - m.W 2 3) := h0
  have z1 : (m.U 0 + m.U 2 + m.U 3 + m.U 4) ≤ 0 := le_of_not_gt h1
  have z2 : (-m.U 0 + m.U 2 + m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 0 + m.U 4) + (m.U 0 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) + (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) + (m.U 2 + m.U 3))]
  have a1 : abs ((m.U 0 + m.U 4) - (m.U 0 + m.U 4)) ≤ abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 2 + m.U 3) - (m.U 2 + m.U 3)), neg_le_abs ((m.U 2 + m.U 3) - (m.U 2 + m.U 3))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

theorem c34847 (m : Model) : 0 < v2808 m → ¬ 0 < v2789 m → ¬ 0 < v2809 m → False := by
  intro h0 h1 h2
  have z0 : 0 < (m.W 2 6 - m.W 3 4) := h0
  have z1 : (-m.U 2 - m.U 3 - m.U 4 - m.U 6) ≤ 0 := le_of_not_gt h1
  have z2 : (m.U 2 - m.U 3 - m.U 4 + m.U 6) ≤ 0 := le_of_not_gt h2
  have a0 : abs ((m.U 2 + m.U 6) + (m.U 2 + m.U 6)) ≤ abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) + (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) + (m.U 3 + m.U 4))]
  have a1 : abs ((m.U 2 + m.U 6) - (m.U 2 + m.U 6)) ≤ abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)) := by
    rw [abs_le]
    constructor <;> linarith only [z0, z1, z2, le_abs_self ((m.U 3 + m.U 4) - (m.U 3 + m.U 4)), neg_le_abs ((m.U 3 + m.U 4) - (m.U 3 + m.U 4))]
  have norm (i j : Fin 7) : SevenLogWeights.edge (m.U i + m.U j) = m.W i j :=
    (SevenLogWeights.w_as_edge (m.hp i) (m.hp j)).symm
  have out := SevenLogWeights.edge_add_le a0 a1
  simp only [norm] at out
  linarith only [out, z0, z1, z2]

end RectangularCircumradii.Signed.SevenMix
