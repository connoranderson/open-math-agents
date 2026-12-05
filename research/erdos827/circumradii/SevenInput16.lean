import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c31835 (m : Model) : 0 < v2796 m → m.v 66 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 3) = F (m.x 1) (m.x 4) (m.x 6) := (perm123 m).symm.trans (h1.trans (perm146 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2796,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31886 (m : Model) : m.hi 867 → ¬ 0 < v2816 m → False := by
  intro h0 h1
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 4 * m.x 6 * m.x 3 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v2816,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31902 (m : Model) : 0 < v2832 m → m.v 17 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 3) = F (m.x 0) (m.x 5) (m.x 6) := (perm023 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2832,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31903 (m : Model) : 0 < v2833 m → m.v 17 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 3) = F (m.x 0) (m.x 5) (m.x 6) := (perm023 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2833,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31906 (m : Model) : 0 < v2834 m → m.v 66 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 3) = F (m.x 1) (m.x 5) (m.x 6) := (perm123 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2834,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31907 (m : Model) : 0 < v2836 m → m.v 66 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 3) = F (m.x 1) (m.x 5) (m.x 6) := (perm123 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2836,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31916 (m : Model) : 0 < v2840 m → m.v 19 = m.v 27 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 5) = F (m.x 0) (m.x 3) (m.x 6) := (perm025 m).symm.trans (h1.trans (perm036 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2840,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31918 (m : Model) : m.v 19 = m.v 27 → ¬ 0 < v2842 m → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 5) = F (m.x 0) (m.x 3) (m.x 6) := (perm025 m).symm.trans (h0.trans (perm036 m))
  have pair : m.x 2 * m.x 5 < m.x 3 * m.x 6 := lt_prod (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 3)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 1) (m.x 2) (m.x 5) < F (m.x 1) (m.x 3) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2842,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31920 (m : Model) : 0 < v2842 m → m.v 68 = m.v 76 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 5) = F (m.x 1) (m.x 3) (m.x 6) := (perm125 m).symm.trans (h1.trans (perm136 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2842,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31921 (m : Model) : 0 < v2844 m → m.v 68 = m.v 76 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 5) = F (m.x 1) (m.x 3) (m.x 6) := (perm125 m).symm.trans (h1.trans (perm136 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2844,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31922 (m : Model) : m.v 68 = m.v 76 → ¬ 0 < v2841 m → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 5) = F (m.x 1) (m.x 3) (m.x 6) := (perm125 m).symm.trans (h0.trans (perm136 m))
  have pair : m.x 2 * m.x 5 < m.x 3 * m.x 6 := lt_prod (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 3)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 0) (m.x 3) (m.x 6) < F (m.x 0) (m.x 2) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2841,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31950 (m : Model) : 0 < v2855 m → m.v 132 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 2) (m.x 6) = F (m.x 4) (m.x 3) (m.x 5) := (perm426 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2855,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31951 (m : Model) : 0 < v2853 m → m.v 132 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 2) (m.x 6) = F (m.x 4) (m.x 3) (m.x 5) := (perm426 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2853,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31955 (m : Model) : m.v 132 = m.v 180 → ¬ m.outer 874 → ¬ 0 < v2846 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 4) (m.x 2) (m.x 6) = F (m.x 4) (m.x 3) (m.x 5) := (perm426 m).symm.trans (h0.trans (perm435 m))
  have pair : m.x 2 * m.x 6 < m.x 3 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have row := input_pair_lt (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) pair
  have denied := not_lt.mp h2
  simp only [v2846,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31974 (m : Model) : 0 < v2872 m → m.v 18 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 4) = F (m.x 0) (m.x 5) (m.x 6) := (perm024 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2872,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31978 (m : Model) : 0 < v2874 m → m.v 67 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 4) = F (m.x 1) (m.x 5) (m.x 6) := (perm124 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2874,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31979 (m : Model) : 0 < v2876 m → m.v 67 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 4) = F (m.x 1) (m.x 5) (m.x 6) := (perm124 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2876,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31980 (m : Model) : m.v 67 = m.v 90 → ¬ 0 < v2873 m → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 4) = F (m.x 1) (m.x 5) (m.x 6) := (perm124 m).symm.trans (h0.trans (perm156 m))
  have pair : m.x 2 * m.x 4 < m.x 5 * m.x 6 := lt_prod (m.ord (by decide : (2:Fin 7) < 5)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 5)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 0) (m.x 5) (m.x 6) < F (m.x 0) (m.x 2) (m.x 4) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2873,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31988 (m : Model) : 0 < v2880 m → m.v 19 = m.v 34 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 5) = F (m.x 0) (m.x 4) (m.x 6) := (perm025 m).symm.trans (h1.trans (perm046 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2880,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31989 (m : Model) : 0 < v2881 m → m.v 19 = m.v 34 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 5) = F (m.x 0) (m.x 4) (m.x 6) := (perm025 m).symm.trans (h1.trans (perm046 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2881,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31990 (m : Model) : m.v 19 = m.v 34 → ¬ 0 < v2882 m → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 5) = F (m.x 0) (m.x 4) (m.x 6) := (perm025 m).symm.trans (h0.trans (perm046 m))
  have pair : m.x 2 * m.x 5 < m.x 4 * m.x 6 := lt_prod (m.ord (by decide : (2:Fin 7) < 4)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 4)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 1) (m.x 2) (m.x 5) < F (m.x 1) (m.x 4) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2882,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32000 (m : Model) : 0 < v2886 m → m.outer 923 → False := by
  intro h0 h1
  have pair : m.x 4 * m.x 5 ≤ m.x 2 * m.x 6 := h1.le
  have row := input_pair_le (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) pair
  have denied := h0
  simp only [v2886,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c32014 (m : Model) : 0 < v2894 m → m.v 69 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm126 m).symm.trans (h1.trans (perm145 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2894,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32015 (m : Model) : 0 < v2892 m → m.v 69 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm126 m).symm.trans (h1.trans (perm145 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2892,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32020 (m : Model) : m.v 69 = m.v 82 → ¬ m.outer 923 → ¬ 0 < v2891 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 1) (m.x 2) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm126 m).symm.trans (h0.trans (perm145 m))
  have pair : m.x 2 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 0) (m.x 4) (m.x 5) < F (m.x 0) (m.x 2) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v2891,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32042 (m : Model) : m.hi 1266 → ¬ 0 < v2908 m → False := by
  intro h0 h1
  have quart : 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 := h0
  have row := input_qpos (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2908,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c32072 (m : Model) : 0 < v2926 m → m.outer 1266 → False := by
  intro h0 h1
  have pair : m.x 4 * m.x 5 ≤ m.x 3 * m.x 6 := h1.le
  have row := input_pair_le (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) pair
  have denied := h0
  simp only [v2926,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c32073 (m : Model) : 0 < v2927 m → m.outer 1266 → m.hi 1266 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 := h2
  have quart_order : 1 < m.x 4 * m.x 5 * m.x 3 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 4 * m.x 5 ≤ m.x 3 * m.x 6 := h1.le
  have row : SevenLogWeights.w (m.x 4) (m.x 5) ≤ SevenLogWeights.w (m.x 3) (m.x 6) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2927,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32075 (m : Model) : 0 < v2929 m → ¬ m.outer 1266 → False := by
  intro h0 h1
  have pair : m.x 3 * m.x 6 ≤ m.x 4 * m.x 5 := not_lt.mp h1
  have row := input_pair_le (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) pair
  have denied := h0
  simp only [v2929,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c32076 (m : Model) : 0 < v2928 m → m.hi 1266 → ¬ m.outer 1266 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 := h1
  have quart_order : 1 < m.x 3 * m.x 6 * m.x 4 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 3 * m.x 6 ≤ m.x 4 * m.x 5 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 3) (m.x 6) ≤ SevenLogWeights.w (m.x 4) (m.x 5) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2928,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
