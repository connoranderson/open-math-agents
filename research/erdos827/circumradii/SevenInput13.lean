import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c31311 (m : Model) : ¬ m.hi 474 → ¬ 0 < v2497 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 5 * m.x 2 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v2497,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31316 (m : Model) : m.hi 474 → ¬ 0 < v2502 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 1 * m.x 5 * m.x 4 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2502,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31317 (m : Model) : ¬ m.hi 474 → ¬ 0 < v2503 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 5 * m.x 4 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2503,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31320 (m : Model) : m.hi 474 → ¬ 0 < v2506 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2506,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31323 (m : Model) : ¬ m.hi 475 → ¬ 0 < v2509 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2509,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31325 (m : Model) : ¬ m.hi 475 → ¬ 0 < v2511 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 6 * m.x 1 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 2 < m.x 4 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 4)) (m.ord (by decide : (2:Fin 7) < 6)) (m.hp 2) (m.hp 4)
  have row : SevenLogWeights.w (m.x 4) (m.x 6) < SevenLogWeights.w (m.x 1) (m.x 2) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2511,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31330 (m : Model) : 0 < v2514 m → m.v 66 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 2) = F (m.x 3) (m.x 4) (m.x 6) := (perm312 m).symm.trans (h1.trans (perm346 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2514,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31331 (m : Model) : 0 < v2516 m → m.v 66 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 2) = F (m.x 3) (m.x 4) (m.x 6) := (perm312 m).symm.trans (h1.trans (perm346 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2516,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31338 (m : Model) : m.hi 475 → ¬ 0 < v2518 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 4 * m.x 2 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 4 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 2)
  have row : SevenLogWeights.w (m.x 1) (m.x 4) < SevenLogWeights.w (m.x 2) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2518,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31339 (m : Model) : ¬ m.hi 475 → ¬ 0 < v2519 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 1 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 4 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 6) < SevenLogWeights.w (m.x 1) (m.x 4) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2519,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31344 (m : Model) : 0 < v2522 m → m.v 74 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 4) = F (m.x 3) (m.x 2) (m.x 6) := (perm314 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2522,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31345 (m : Model) : 0 < v2524 m → m.v 74 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 4) = F (m.x 3) (m.x 2) (m.x 6) := (perm314 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2524,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31352 (m : Model) : 0 < v2526 m → m.outer 475 → False := by
  intro h0 h1
  have pair : m.x 2 * m.x 4 ≤ m.x 1 * m.x 6 := h1.le
  have row := input_pair_le (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) pair
  have denied := h0
  simp only [v2526,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31353 (m : Model) : 0 < v2527 m → m.outer 475 → m.hi 475 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 := h2
  have quart_order : 1 < m.x 2 * m.x 4 * m.x 1 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 4 ≤ m.x 1 * m.x 6 := h1.le
  have row : SevenLogWeights.w (m.x 2) (m.x 4) ≤ SevenLogWeights.w (m.x 1) (m.x 6) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2527,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31354 (m : Model) : 0 < v2528 m → m.outer 475 → ¬ m.hi 475 → False := by
  intro h0 h1 h2
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h2)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 2 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 4 ≤ m.x 1 * m.x 6 := h1.le
  have row : SevenLogWeights.w (m.x 1) (m.x 6) ≤ SevenLogWeights.w (m.x 2) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2528,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31355 (m : Model) : 0 < v2529 m → ¬ m.outer 475 → False := by
  intro h0 h1
  have pair : m.x 1 * m.x 6 ≤ m.x 2 * m.x 4 := not_lt.mp h1
  have row := input_pair_le (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) pair
  have denied := h0
  simp only [v2529,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31357 (m : Model) : 0 < v2527 m → ¬ m.hi 475 → ¬ m.outer 475 → False := by
  intro h0 h1 h2
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h1)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 4 * m.x 1 * m.x 6 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 6 ≤ m.x 2 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 2) (m.x 4) ≤ SevenLogWeights.w (m.x 1) (m.x 6) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2527,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31358 (m : Model) : 0 < v2530 m → m.v 13 = m.v 18 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 6) = F (m.x 0) (m.x 2) (m.x 4) := (perm016 m).symm.trans (h1.trans (perm024 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2530,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31359 (m : Model) : 0 < v2531 m → m.v 13 = m.v 18 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 6) = F (m.x 0) (m.x 2) (m.x 4) := (perm016 m).symm.trans (h1.trans (perm024 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2531,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31382 (m : Model) : m.hi 475 → ¬ 0 < v2536 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 4 * m.x 6 * m.x 2 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2536,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31383 (m : Model) : ¬ m.hi 475 → ¬ 0 < v2537 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 6 * m.x 2 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v2537,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31388 (m : Model) : m.hi 475 → ¬ 0 < v2542 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 6 * m.x 4 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2542,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31389 (m : Model) : ¬ m.hi 475 → ¬ 0 < v2543 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 4 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2543,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31392 (m : Model) : m.hi 475 → ¬ 0 < v2546 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 2 * m.x 6 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2546,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31393 (m : Model) : ¬ m.hi 475 → ¬ 0 < v2547 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 2 * m.x 6 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2547,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31394 (m : Model) : m.hi 482 → ¬ 0 < v2548 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have row := input_qpos (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2548,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31395 (m : Model) : ¬ m.hi 482 → ¬ 0 < v2549 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2549,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31396 (m : Model) : m.hi 482 → ¬ 0 < v2550 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 2 < m.x 5 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 5)) (m.ord (by decide : (2:Fin 7) < 6)) (m.hp 2) (m.hp 5)
  have row : SevenLogWeights.w (m.x 1) (m.x 2) < SevenLogWeights.w (m.x 5) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2550,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31399 (m : Model) : 0 < v2553 m → m.v 9 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 2) = F (m.x 0) (m.x 5) (m.x 6) := (perm012 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2553,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31410 (m : Model) : m.hi 482 → ¬ 0 < v2558 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 5 * m.x 2 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have row : SevenLogWeights.w (m.x 1) (m.x 5) < SevenLogWeights.w (m.x 2) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2558,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
