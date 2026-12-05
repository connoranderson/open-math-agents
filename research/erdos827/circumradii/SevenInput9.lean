import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30624 (m : Model) : 0 < v2122 m → m.v 25 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 2) (m.x 6) := (perm304 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2122,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30625 (m : Model) : 0 < v2124 m → m.v 25 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 2) (m.x 6) := (perm304 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2124,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30635 (m : Model) : 0 < v2129 m → ¬ m.outer 132 → False := by
  intro h0 h1
  have pair : m.x 0 * m.x 6 ≤ m.x 2 * m.x 4 := not_lt.mp h1
  have row := input_pair_le (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) pair
  have denied := h0
  simp only [v2129,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30662 (m : Model) : m.hi 132 → ¬ 0 < v2136 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 4 * m.x 6 * m.x 2 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2136,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30663 (m : Model) : ¬ m.hi 132 → ¬ 0 < v2137 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 6 * m.x 2 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v2137,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30665 (m : Model) : ¬ m.hi 132 → ¬ 0 < v2139 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 4 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v2139,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30666 (m : Model) : m.hi 132 → ¬ 0 < v2140 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 2 * m.x 4 * m.x 6 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2140,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30667 (m : Model) : ¬ m.hi 132 → ¬ 0 < v2141 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 4 * m.x 6 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v2141,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30670 (m : Model) : m.hi 132 → ¬ 0 < v2144 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 6 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2144,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30672 (m : Model) : m.hi 132 → ¬ 0 < v2146 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 2 * m.x 6 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2146,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30673 (m : Model) : ¬ m.hi 132 → ¬ 0 < v2147 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 2 * m.x 6 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2147,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30674 (m : Model) : m.hi 139 → ¬ 0 < v2148 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have row := input_qpos (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2148,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30676 (m : Model) : m.hi 139 → ¬ 0 < v2150 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 2 < m.x 5 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 5)) (m.ord (by decide : (2:Fin 7) < 6)) (m.hp 2) (m.hp 5)
  have row : SevenLogWeights.w (m.x 0) (m.x 2) < SevenLogWeights.w (m.x 5) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2150,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30679 (m : Model) : 0 < v2153 m → m.v 9 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 2) = F (m.x 1) (m.x 5) (m.x 6) := (perm102 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2153,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30682 (m : Model) : 0 < v2154 m → m.v 17 = m.v 188 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 2) = F (m.x 3) (m.x 5) (m.x 6) := (perm302 m).symm.trans (h1.trans (perm356 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2154,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30690 (m : Model) : m.hi 139 → ¬ 0 < v2158 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 2 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have row : SevenLogWeights.w (m.x 0) (m.x 5) < SevenLogWeights.w (m.x 2) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2158,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30691 (m : Model) : ¬ m.hi 139 → ¬ 0 < v2159 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 0 * m.x 5 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 5) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2159,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30696 (m : Model) : 0 < v2162 m → m.v 26 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 2) (m.x 6) := (perm305 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2162,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30697 (m : Model) : 0 < v2164 m → m.v 26 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 2) (m.x 6) := (perm305 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2164,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30699 (m : Model) : m.v 26 = m.v 125 → ¬ 0 < v2163 m → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 2) (m.x 6) := (perm305 m).symm.trans (h0.trans (perm326 m))
  have pair : m.x 0 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 4) (m.x 0) (m.x 5) < F (m.x 4) (m.x 2) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2163,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30700 (m : Model) : 0 < v2163 m → m.v 33 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 2) (m.x 6) := (perm405 m).symm.trans (h1.trans (perm426 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2163,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30701 (m : Model) : 0 < v2165 m → m.v 33 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 2) (m.x 6) := (perm405 m).symm.trans (h1.trans (perm426 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2165,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30703 (m : Model) : m.v 33 = m.v 132 → ¬ 0 < v2164 m → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 2) (m.x 6) := (perm405 m).symm.trans (h0.trans (perm426 m))
  have pair : m.x 0 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 3) (m.x 2) (m.x 6) < F (m.x 3) (m.x 0) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 0) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2164,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30726 (m : Model) : 0 < v2175 m → m.v 34 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 6) = F (m.x 4) (m.x 2) (m.x 5) := (perm406 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2175,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30727 (m : Model) : 0 < v2173 m → m.v 34 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 6) = F (m.x 4) (m.x 2) (m.x 5) := (perm406 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2173,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30734 (m : Model) : m.hi 139 → ¬ 0 < v2176 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 5 * m.x 6 * m.x 2 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2176,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30735 (m : Model) : ¬ m.hi 139 → ¬ 0 < v2177 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 5 * m.x 6 * m.x 2 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v2177,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30738 (m : Model) : m.hi 139 → ¬ 0 < v2180 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 2 * m.x 5 * m.x 6 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2180,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30740 (m : Model) : m.hi 139 → ¬ 0 < v2182 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 6 * m.x 5 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2182,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30744 (m : Model) : m.hi 139 → ¬ 0 < v2186 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 2 * m.x 6 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2186,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
