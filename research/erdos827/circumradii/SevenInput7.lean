import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30266 (m : Model) : m.v 26 = m.v 76 → ¬ 0 < v1921 m → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 1) (m.x 6) := (perm305 m).symm.trans (h0.trans (perm316 m))
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 1)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 2) (m.x 1) (m.x 6) < F (m.x 2) (m.x 0) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 0) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v1921,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30267 (m : Model) : m.v 26 = m.v 76 → ¬ 0 < v1923 m → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 1) (m.x 6) := (perm305 m).symm.trans (h0.trans (perm316 m))
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 1)
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 4) (m.x 0) (m.x 5) < F (m.x 4) (m.x 1) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1923,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30268 (m : Model) : 0 < v1923 m → m.v 33 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 1) (m.x 6) := (perm405 m).symm.trans (h1.trans (perm416 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1923,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30269 (m : Model) : 0 < v1925 m → m.v 33 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 1) (m.x 6) := (perm405 m).symm.trans (h1.trans (perm416 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1925,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30271 (m : Model) : m.v 33 = m.v 83 → ¬ 0 < v1924 m → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 1) (m.x 6) := (perm405 m).symm.trans (h0.trans (perm416 m))
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 1)
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 3) (m.x 1) (m.x 6) < F (m.x 3) (m.x 0) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 0) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v1924,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30302 (m : Model) : m.hi 90 → ¬ 0 < v1936 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 5 * m.x 6 * m.x 1 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1936,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30303 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1937 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 5 * m.x 6 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1937,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30305 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1939 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 5 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1939,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30308 (m : Model) : m.hi 90 → ¬ 0 < v1942 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 6 * m.x 5 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v1942,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30309 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1943 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 6 * m.x 5 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1943,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30310 (m : Model) : m.hi 90 → ¬ 0 < v1944 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 6 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1944,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30312 (m : Model) : m.hi 90 → ¬ 0 < v1946 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 1 * m.x 6 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1946,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30313 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1947 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 1 * m.x 6 * m.x 5 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v1947,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30315 (m : Model) : ¬ m.hi 123 → ¬ 0 < v1949 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) quart
  have denied := not_lt.mp h1
  simp only [v1949,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30322 (m : Model) : 0 < v1954 m → m.v 19 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 2) = F (m.x 5) (m.x 3) (m.x 4) := (perm502 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1954,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30323 (m : Model) : 0 < v1956 m → m.v 19 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 2) = F (m.x 5) (m.x 3) (m.x 4) := (perm502 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1956,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30327 (m : Model) : 0 < v1957 m → m.v 20 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 2) = F (m.x 6) (m.x 3) (m.x 4) := (perm602 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1957,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30385 (m : Model) : ¬ m.hi 123 → ¬ 0 < v1987 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 2 * m.x 4 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v1987,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30387 (m : Model) : ¬ m.hi 124 → ¬ 0 < v1989 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v1989,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30403 (m : Model) : ¬ m.hi 124 → ¬ 0 < v1999 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 5 * m.x 0 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 3 < m.x 2 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (3:Fin 7) < 5)) (m.hp 3) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 5) < SevenLogWeights.w (m.x 0) (m.x 3) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1999,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30409 (m : Model) : 0 < v2004 m → m.v 25 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 2) (m.x 5) := (perm403 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2004,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30422 (m : Model) : 0 < v2010 m → m.v 12 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 5) = F (m.x 1) (m.x 2) (m.x 3) := (perm105 m).symm.trans (h1.trans (perm123 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2010,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30423 (m : Model) : 0 < v2011 m → m.v 12 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 5) = F (m.x 1) (m.x 2) (m.x 3) := (perm105 m).symm.trans (h1.trans (perm123 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2011,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30459 (m : Model) : ¬ m.hi 125 → ¬ 0 < v2029 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2029,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30461 (m : Model) : ¬ m.hi 125 → ¬ 0 < v2031 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 3 * m.x 6 * m.x 0 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 2 < m.x 3 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 3)) (m.ord (by decide : (2:Fin 7) < 6)) (m.hp 2) (m.hp 3)
  have row : SevenLogWeights.w (m.x 3) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 2) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2031,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30466 (m : Model) : 0 < v2034 m → m.v 18 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 2) = F (m.x 4) (m.x 3) (m.x 6) := (perm402 m).symm.trans (h1.trans (perm436 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2034,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30467 (m : Model) : 0 < v2036 m → m.v 18 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 2) = F (m.x 4) (m.x 3) (m.x 6) := (perm402 m).symm.trans (h1.trans (perm436 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2036,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30470 (m : Model) : 0 < v2035 m → m.v 19 = m.v 188 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 2) = F (m.x 5) (m.x 3) (m.x 6) := (perm502 m).symm.trans (h1.trans (perm536 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2035,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30480 (m : Model) : 0 < v2042 m → m.v 25 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 2) (m.x 6) := (perm403 m).symm.trans (h1.trans (perm426 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2042,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30490 (m : Model) : 0 < v2048 m → m.outer 125 → ¬ m.hi 125 → False := by
  intro h0 h1 h2
  have quart : m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h2)
    (m.nu 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 6 * m.x 2 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 3 ≤ m.x 0 * m.x 6 := h1.le
  have row : SevenLogWeights.w (m.x 0) (m.x 6) ≤ SevenLogWeights.w (m.x 2) (m.x 3) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2048,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
