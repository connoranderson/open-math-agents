import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30491 (m : Model) : 0 < v2049 m → ¬ m.outer 125 → False := by
  intro h0 h1
  have pair : m.x 0 * m.x 6 ≤ m.x 2 * m.x 3 := not_lt.mp h1
  have row := input_pair_le (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) pair
  have denied := h0
  simp only [v2049,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30494 (m : Model) : 0 < v2050 m → m.v 13 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 6) = F (m.x 1) (m.x 2) (m.x 3) := (perm106 m).symm.trans (h1.trans (perm123 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2050,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30495 (m : Model) : 0 < v2051 m → m.v 13 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 6) = F (m.x 1) (m.x 2) (m.x 3) := (perm106 m).symm.trans (h1.trans (perm123 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2051,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30521 (m : Model) : ¬ m.hi 125 → ¬ 0 < v2059 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 3 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v2059,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30530 (m : Model) : m.hi 131 → ¬ 0 < v2068 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h0
  have row := input_qpos (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v2068,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30532 (m : Model) : m.hi 131 → ¬ 0 < v2070 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 2 < m.x 4 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 4)) (m.ord (by decide : (2:Fin 7) < 5)) (m.hp 2) (m.hp 4)
  have row : SevenLogWeights.w (m.x 0) (m.x 2) < SevenLogWeights.w (m.x 4) (m.x 5) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2070,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30538 (m : Model) : 0 < v2074 m → m.v 17 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 2) = F (m.x 3) (m.x 4) (m.x 5) := (perm302 m).symm.trans (h1.trans (perm345 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2074,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30539 (m : Model) : 0 < v2076 m → m.v 17 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 2) = F (m.x 3) (m.x 4) (m.x 5) := (perm302 m).symm.trans (h1.trans (perm345 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2076,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30546 (m : Model) : m.hi 131 → ¬ 0 < v2078 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 2 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 2 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 2)
  have row : SevenLogWeights.w (m.x 0) (m.x 4) < SevenLogWeights.w (m.x 2) (m.x 5) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2078,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30547 (m : Model) : ¬ m.hi 131 → ¬ 0 < v2079 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 5 * m.x 0 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 2 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 5) < SevenLogWeights.w (m.x 0) (m.x 4) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2079,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30552 (m : Model) : 0 < v2082 m → m.v 25 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 2) (m.x 5) := (perm304 m).symm.trans (h1.trans (perm325 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2082,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30553 (m : Model) : 0 < v2084 m → m.v 25 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 2) (m.x 5) := (perm304 m).symm.trans (h1.trans (perm325 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2084,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30560 (m : Model) : 0 < v2086 m → m.outer 131 → False := by
  intro h0 h1
  have pair : m.x 2 * m.x 4 ≤ m.x 0 * m.x 5 := h1.le
  have row := input_pair_le (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) pair
  have denied := h0
  simp only [v2086,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30561 (m : Model) : 0 < v2087 m → m.outer 131 → m.hi 131 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h2
  have quart_order : 1 < m.x 2 * m.x 4 * m.x 0 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 4 ≤ m.x 0 * m.x 5 := h1.le
  have row : SevenLogWeights.w (m.x 2) (m.x 4) ≤ SevenLogWeights.w (m.x 0) (m.x 5) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2087,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30563 (m : Model) : 0 < v2089 m → ¬ m.outer 131 → False := by
  intro h0 h1
  have pair : m.x 0 * m.x 5 ≤ m.x 2 * m.x 4 := not_lt.mp h1
  have row := input_pair_le (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) pair
  have denied := h0
  simp only [v2089,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30564 (m : Model) : 0 < v2088 m → m.hi 131 → ¬ m.outer 131 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h1
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 2 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 5 ≤ m.x 2 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 0) (m.x 5) ≤ SevenLogWeights.w (m.x 2) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2088,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30582 (m : Model) : 0 < v2095 m → m.v 41 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 2) (m.x 4) := (perm605 m).symm.trans (h1.trans (perm624 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2095,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30583 (m : Model) : 0 < v2093 m → m.v 41 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 2) (m.x 4) := (perm605 m).symm.trans (h1.trans (perm624 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2093,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30590 (m : Model) : m.hi 131 → ¬ 0 < v2096 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 4 * m.x 5 * m.x 2 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2096,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30591 (m : Model) : ¬ m.hi 131 → ¬ 0 < v2097 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 5 * m.x 2 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v2097,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30596 (m : Model) : m.hi 131 → ¬ 0 < v2102 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 4 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2102,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30597 (m : Model) : ¬ m.hi 131 → ¬ 0 < v2103 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 5 * m.x 4 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2103,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30600 (m : Model) : m.hi 131 → ¬ 0 < v2106 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2106,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30601 (m : Model) : ¬ m.hi 131 → ¬ 0 < v2107 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 2 * m.x 5 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2107,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30602 (m : Model) : m.hi 132 → ¬ 0 < v2108 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 := h0
  have row := input_qpos (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2108,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30610 (m : Model) : 0 < v2114 m → m.v 17 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 2) = F (m.x 3) (m.x 4) (m.x 6) := (perm302 m).symm.trans (h1.trans (perm346 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2114,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30611 (m : Model) : 0 < v2116 m → m.v 17 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 2) = F (m.x 3) (m.x 4) (m.x 6) := (perm302 m).symm.trans (h1.trans (perm346 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2116,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30614 (m : Model) : 0 < v2115 m → m.v 19 = m.v 237 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 2) = F (m.x 5) (m.x 4) (m.x 6) := (perm502 m).symm.trans (h1.trans (perm546 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2115,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30618 (m : Model) : m.hi 132 → ¬ 0 < v2118 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 2 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 2)
  have row : SevenLogWeights.w (m.x 0) (m.x 4) < SevenLogWeights.w (m.x 2) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2118,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30619 (m : Model) : ¬ m.hi 132 → ¬ 0 < v2119 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 0 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 4) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2119,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
