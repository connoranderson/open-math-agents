import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30745 (m : Model) : ¬ m.hi 139 → ¬ 0 < v2187 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 2 * m.x 6 * m.x 5 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2187,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30746 (m : Model) : m.hi 180 → ¬ 0 < v2188 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have row := input_qpos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v2188,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30754 (m : Model) : 0 < v2194 m → m.v 17 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 3) = F (m.x 2) (m.x 4) (m.x 5) := (perm203 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2194,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30755 (m : Model) : 0 < v2196 m → m.v 17 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 3) = F (m.x 2) (m.x 4) (m.x 5) := (perm203 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2196,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30762 (m : Model) : m.hi 180 → ¬ 0 < v2198 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 3 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 3 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 3)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 3)
  have row : SevenLogWeights.w (m.x 0) (m.x 4) < SevenLogWeights.w (m.x 3) (m.x 5) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2198,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30769 (m : Model) : 0 < v2204 m → m.v 18 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 3) (m.x 5) := (perm204 m).symm.trans (h1.trans (perm235 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2204,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30776 (m : Model) : 0 < v2206 m → m.outer 180 → False := by
  intro h0 h1
  have pair : m.x 3 * m.x 4 ≤ m.x 0 * m.x 5 := h1.le
  have row := input_pair_le (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) pair
  have denied := h0
  simp only [v2206,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30780 (m : Model) : 0 < v2208 m → m.hi 180 → ¬ m.outer 180 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h1
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 3 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 5 ≤ m.x 3 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 0) (m.x 5) ≤ SevenLogWeights.w (m.x 3) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2208,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30798 (m : Model) : 0 < v2215 m → m.v 41 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm605 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2215,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30799 (m : Model) : 0 < v2213 m → m.v 41 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm605 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2213,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30803 (m : Model) : m.v 41 = m.v 181 → ¬ m.outer 180 → ¬ 0 < v2206 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm605 m).symm.trans (h0.trans (perm634 m))
  have pair : m.x 0 * m.x 5 < m.x 3 * m.x 4 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have row := input_pair_lt (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) pair
  have denied := not_lt.mp h2
  simp only [v2206,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30806 (m : Model) : m.hi 180 → ¬ 0 < v2216 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 4 * m.x 5 * m.x 3 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v2216,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30810 (m : Model) : m.hi 180 → ¬ 0 < v2220 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 3 * m.x 4 * m.x 5 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2220,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30812 (m : Model) : m.hi 180 → ¬ 0 < v2222 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 4 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2222,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30814 (m : Model) : m.hi 180 → ¬ 0 < v2224 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 5 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2224,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30816 (m : Model) : m.hi 180 → ¬ 0 < v2226 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 3 * m.x 5 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2226,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30818 (m : Model) : m.hi 181 → ¬ 0 < v2228 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := h0
  have row := input_qpos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2228,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30820 (m : Model) : m.hi 181 → ¬ 0 < v2230 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 3 < m.x 4 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 4)) (m.ord (by decide : (3:Fin 7) < 6)) (m.hp 3) (m.hp 4)
  have row : SevenLogWeights.w (m.x 0) (m.x 3) < SevenLogWeights.w (m.x 4) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2230,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30823 (m : Model) : 0 < v2233 m → m.v 10 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 3) = F (m.x 1) (m.x 4) (m.x 6) := (perm103 m).symm.trans (h1.trans (perm146 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2233,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30826 (m : Model) : 0 < v2234 m → m.v 17 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 3) = F (m.x 2) (m.x 4) (m.x 6) := (perm203 m).symm.trans (h1.trans (perm246 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2234,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30827 (m : Model) : 0 < v2236 m → m.v 17 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 3) = F (m.x 2) (m.x 4) (m.x 6) := (perm203 m).symm.trans (h1.trans (perm246 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2236,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30841 (m : Model) : 0 < v2244 m → m.v 18 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 3) (m.x 6) := (perm204 m).symm.trans (h1.trans (perm236 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2244,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30848 (m : Model) : 0 < v2246 m → m.outer 181 → False := by
  intro h0 h1
  have pair : m.x 3 * m.x 4 ≤ m.x 0 * m.x 6 := h1.le
  have row := input_pair_le (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) pair
  have denied := h0
  simp only [v2246,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30852 (m : Model) : 0 < v2248 m → m.hi 181 → ¬ m.outer 181 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := h1
  have quart_order : 1 < m.x 0 * m.x 6 * m.x 3 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 6 ≤ m.x 3 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 0) (m.x 6) ≤ SevenLogWeights.w (m.x 3) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2248,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30870 (m : Model) : 0 < v2255 m → m.v 41 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 6) = F (m.x 5) (m.x 3) (m.x 4) := (perm506 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2255,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30871 (m : Model) : 0 < v2253 m → m.v 41 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 6) = F (m.x 5) (m.x 3) (m.x 4) := (perm506 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2253,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30884 (m : Model) : m.hi 181 → ¬ 0 < v2262 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 6 * m.x 4 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2262,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30886 (m : Model) : m.hi 181 → ¬ 0 < v2264 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 6 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2264,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30888 (m : Model) : m.hi 181 → ¬ 0 < v2266 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 3 * m.x 6 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2266,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30895 (m : Model) : 0 < v2273 m → m.v 10 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 3) = F (m.x 1) (m.x 5) (m.x 6) := (perm103 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2273,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
