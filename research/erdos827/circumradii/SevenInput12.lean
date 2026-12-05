import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c31143 (m : Model) : 0 < v2411 m → m.v 12 = m.v 17 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 5) = F (m.x 0) (m.x 2) (m.x 3) := (perm015 m).symm.trans (h1.trans (perm023 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2411,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31173 (m : Model) : ¬ m.hi 467 → ¬ 0 < v2423 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 5 * m.x 3 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2423,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31175 (m : Model) : ¬ m.hi 467 → ¬ 0 < v2425 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 3 * m.x 5 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2425,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31179 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2429 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2429,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31186 (m : Model) : 0 < v2434 m → m.v 67 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 2) = F (m.x 4) (m.x 3) (m.x 6) := (perm412 m).symm.trans (h1.trans (perm436 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2434,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31187 (m : Model) : 0 < v2436 m → m.v 67 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 2) = F (m.x 4) (m.x 3) (m.x 6) := (perm412 m).symm.trans (h1.trans (perm436 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2436,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31195 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2439 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 1 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 3 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (3:Fin 7) < 6)) (m.hp 3) (m.hp 2)
  have row : SevenLogWeights.w (m.x 2) (m.x 6) < SevenLogWeights.w (m.x 1) (m.x 3) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2439,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31200 (m : Model) : 0 < v2442 m → m.v 74 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 3) = F (m.x 4) (m.x 2) (m.x 6) := (perm413 m).symm.trans (h1.trans (perm426 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2442,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31210 (m : Model) : 0 < v2448 m → m.outer 468 → ¬ m.hi 468 → False := by
  intro h0 h1 h2
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h2)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 2 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 3 ≤ m.x 1 * m.x 6 := h1.le
  have row : SevenLogWeights.w (m.x 1) (m.x 6) ≤ SevenLogWeights.w (m.x 2) (m.x 3) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2448,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31211 (m : Model) : 0 < v2449 m → ¬ m.outer 468 → False := by
  intro h0 h1
  have pair : m.x 1 * m.x 6 ≤ m.x 2 * m.x 3 := not_lt.mp h1
  have row := input_pair_le (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) pair
  have denied := h0
  simp only [v2449,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31214 (m : Model) : 0 < v2450 m → m.v 13 = m.v 17 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 6) = F (m.x 0) (m.x 2) (m.x 3) := (perm016 m).symm.trans (h1.trans (perm023 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2450,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31215 (m : Model) : 0 < v2451 m → m.v 13 = m.v 17 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 6) = F (m.x 0) (m.x 2) (m.x 3) := (perm016 m).symm.trans (h1.trans (perm023 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) eql
  have denied := h0
  simp only [v2451,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31239 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2457 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 3 * m.x 6 * m.x 2 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v2457,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31241 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2459 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 6 * m.x 3 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v2459,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31243 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2461 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 3 * m.x 6 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v2461,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31245 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2463 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 3 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2463,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31249 (m : Model) : ¬ m.hi 468 → ¬ 0 < v2467 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 2 * m.x 6 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v2467,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31251 (m : Model) : ¬ m.hi 474 → ¬ 0 < v2469 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v2469,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31269 (m : Model) : 0 < v2481 m → m.v 11 = m.v 19 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 4) = F (m.x 0) (m.x 2) (m.x 5) := (perm014 m).symm.trans (h1.trans (perm025 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2481,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31272 (m : Model) : 0 < v2482 m → m.v 74 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 4) = F (m.x 3) (m.x 2) (m.x 5) := (perm314 m).symm.trans (h1.trans (perm325 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2482,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31273 (m : Model) : 0 < v2484 m → m.v 74 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 4) = F (m.x 3) (m.x 2) (m.x 5) := (perm314 m).symm.trans (h1.trans (perm325 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2484,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31276 (m : Model) : 0 < v2483 m → m.v 83 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 4) = F (m.x 6) (m.x 2) (m.x 5) := (perm614 m).symm.trans (h1.trans (perm625 m))
  have row := input_tri_eq (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2483,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31280 (m : Model) : 0 < v2486 m → m.outer 474 → False := by
  intro h0 h1
  have pair : m.x 2 * m.x 4 ≤ m.x 1 * m.x 5 := h1.le
  have row := input_pair_le (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) pair
  have denied := h0
  simp only [v2486,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31281 (m : Model) : 0 < v2487 m → m.outer 474 → m.hi 474 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 := h2
  have quart_order : 1 < m.x 2 * m.x 4 * m.x 1 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 4 ≤ m.x 1 * m.x 5 := h1.le
  have row : SevenLogWeights.w (m.x 2) (m.x 4) ≤ SevenLogWeights.w (m.x 1) (m.x 5) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2487,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31283 (m : Model) : 0 < v2489 m → ¬ m.outer 474 → False := by
  intro h0 h1
  have pair : m.x 1 * m.x 5 ≤ m.x 2 * m.x 4 := not_lt.mp h1
  have row := input_pair_le (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) pair
  have denied := h0
  simp only [v2489,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31286 (m : Model) : 0 < v2490 m → m.v 12 = m.v 18 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 5) = F (m.x 0) (m.x 2) (m.x 4) := (perm015 m).symm.trans (h1.trans (perm024 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2490,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31287 (m : Model) : 0 < v2491 m → m.v 12 = m.v 18 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 5) = F (m.x 0) (m.x 2) (m.x 4) := (perm015 m).symm.trans (h1.trans (perm024 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2491,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31302 (m : Model) : 0 < v2495 m → m.v 90 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 5) = F (m.x 6) (m.x 2) (m.x 4) := (perm615 m).symm.trans (h1.trans (perm624 m))
  have row := input_tri_eq (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2495,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31303 (m : Model) : 0 < v2493 m → m.v 90 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 5) = F (m.x 6) (m.x 2) (m.x 4) := (perm615 m).symm.trans (h1.trans (perm624 m))
  have row := input_tri_eq (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v2493,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31310 (m : Model) : m.hi 474 → ¬ 0 < v2496 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 4 * m.x 5 * m.x 2 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2496,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
