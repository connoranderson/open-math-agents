import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30898 (m : Model) : 0 < v2274 m → m.v 17 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 3) = F (m.x 2) (m.x 5) (m.x 6) := (perm203 m).symm.trans (h1.trans (perm256 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2274,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30899 (m : Model) : 0 < v2276 m → m.v 17 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 3) = F (m.x 2) (m.x 5) (m.x 6) := (perm203 m).symm.trans (h1.trans (perm256 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2276,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30942 (m : Model) : 0 < v2295 m → m.v 34 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 6) = F (m.x 4) (m.x 3) (m.x 5) := (perm406 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2295,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30960 (m : Model) : m.hi 188 → ¬ 0 < v2306 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 3 * m.x 6 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2306,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30966 (m : Model) : 0 < v2312 m → m.v 11 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 4) = F (m.x 1) (m.x 5) (m.x 6) := (perm104 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2312,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30967 (m : Model) : 0 < v2313 m → m.v 11 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 4) = F (m.x 1) (m.x 5) (m.x 6) := (perm104 m).symm.trans (h1.trans (perm156 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2313,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30981 (m : Model) : 0 < v2321 m → m.v 12 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 0) (m.x 5) = F (m.x 1) (m.x 4) (m.x 6) := (perm105 m).symm.trans (h1.trans (perm146 m))
  have row := input_tri_eq (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2321,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30992 (m : Model) : 0 < v2326 m → m.outer 237 → False := by
  intro h0 h1
  have pair : m.x 4 * m.x 5 ≤ m.x 0 * m.x 6 := h1.le
  have row := input_pair_le (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) pair
  have denied := h0
  simp only [v2326,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31006 (m : Model) : 0 < v2334 m → m.v 20 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm206 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2334,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31007 (m : Model) : 0 < v2332 m → m.v 20 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm206 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2332,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31014 (m : Model) : 0 < v2335 m → m.v 27 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 6) = F (m.x 3) (m.x 4) (m.x 5) := (perm306 m).symm.trans (h1.trans (perm345 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2335,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31021 (m : Model) : m.v 27 = m.v 180 → ¬ m.outer 237 → ¬ 0 < v2332 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 3) (m.x 0) (m.x 6) = F (m.x 3) (m.x 4) (m.x 5) := (perm306 m).symm.trans (h0.trans (perm345 m))
  have pair : m.x 0 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 2) (m.x 4) (m.x 5) < F (m.x 2) (m.x 0) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 0) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v2332,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31028 (m : Model) : m.hi 237 → ¬ 0 < v2342 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 6 * m.x 5 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2342,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31035 (m : Model) : ¬ m.hi 466 → ¬ 0 < v2349 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) quart
  have denied := not_lt.mp h1
  simp only [v2349,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31051 (m : Model) : ¬ m.hi 466 → ¬ 0 < v2359 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 4 * m.x 1 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 3 < m.x 2 * m.x 4 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (3:Fin 7) < 4)) (m.hp 3) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 4) < SevenLogWeights.w (m.x 1) (m.x 3) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2359,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31057 (m : Model) : 0 < v2364 m → m.v 75 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 1) (m.x 3) = F (m.x 5) (m.x 2) (m.x 4) := (perm513 m).symm.trans (h1.trans (perm524 m))
  have row := input_tri_eq (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2364,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31060 (m : Model) : 0 < v2363 m → m.v 76 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 3) = F (m.x 6) (m.x 2) (m.x 4) := (perm613 m).symm.trans (h1.trans (perm624 m))
  have row := input_tri_eq (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2363,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31063 (m : Model) : m.v 76 = m.v 132 → ¬ 0 < v2364 m → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 3) = F (m.x 6) (m.x 2) (m.x 4) := (perm613 m).symm.trans (h0.trans (perm624 m))
  have pair : m.x 1 * m.x 3 < m.x 2 * m.x 4 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (3:Fin 7) < 4)) (m.hp 3) (m.hp 2)
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 5) (m.x 2) (m.x 4) < F (m.x 5) (m.x 1) (m.x 3) := by
    apply ((other_anchor_iff (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v2364,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31066 (m : Model) : 0 < v2368 m → m.outer 466 → ¬ m.hi 466 → False := by
  intro h0 h1 h2
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h2)
    (m.nu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 4 * m.x 2 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 3 ≤ m.x 1 * m.x 4 := h1.le
  have row : SevenLogWeights.w (m.x 1) (m.x 4) ≤ SevenLogWeights.w (m.x 2) (m.x 3) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2368,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31070 (m : Model) : 0 < v2370 m → m.v 11 = m.v 17 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 4) = F (m.x 0) (m.x 2) (m.x 3) := (perm014 m).symm.trans (h1.trans (perm023 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2370,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31071 (m : Model) : 0 < v2371 m → m.v 11 = m.v 17 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 4) = F (m.x 0) (m.x 2) (m.x 3) := (perm014 m).symm.trans (h1.trans (perm023 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2371,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31072 (m : Model) : m.outer 466 → m.v 11 = m.v 17 → ¬ 0 < v2369 m → False := by
  intro h0 h1 h2
  have pair : m.x 2 * m.x 3 < m.x 1 * m.x 4 := h0
  have row := input_pair_lt (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) pair
  have denied := not_lt.mp h2
  simp only [v2369,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31101 (m : Model) : ¬ m.hi 466 → ¬ 0 < v2383 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 4 * m.x 3 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2383,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31105 (m : Model) : ¬ m.hi 466 → ¬ 0 < v2387 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 2 * m.x 4 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v2387,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31107 (m : Model) : ¬ m.hi 467 → ¬ 0 < v2389 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v2389,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31114 (m : Model) : 0 < v2394 m → m.v 67 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 2) = F (m.x 4) (m.x 3) (m.x 5) := (perm412 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2394,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31115 (m : Model) : 0 < v2396 m → m.v 67 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 2) = F (m.x 4) (m.x 3) (m.x 5) := (perm412 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2396,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31128 (m : Model) : 0 < v2402 m → m.v 74 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 3) = F (m.x 4) (m.x 2) (m.x 5) := (perm413 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2402,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31129 (m : Model) : 0 < v2404 m → m.v 74 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 3) = F (m.x 4) (m.x 2) (m.x 5) := (perm413 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2404,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31142 (m : Model) : 0 < v2410 m → m.v 12 = m.v 17 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 5) = F (m.x 0) (m.x 2) (m.x 3) := (perm015 m).symm.trans (h1.trans (perm023 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2410,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
