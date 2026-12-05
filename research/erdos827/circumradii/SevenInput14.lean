import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c31413 (m : Model) : 0 < v2561 m → m.v 12 = m.v 20 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 5) = F (m.x 0) (m.x 2) (m.x 6) := (perm015 m).symm.trans (h1.trans (perm026 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2561,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31416 (m : Model) : 0 < v2562 m → m.v 75 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 5) = F (m.x 3) (m.x 2) (m.x 6) := (perm315 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2562,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31417 (m : Model) : 0 < v2564 m → m.v 75 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 5) = F (m.x 3) (m.x 2) (m.x 6) := (perm315 m).symm.trans (h1.trans (perm326 m))
  have row := input_tri_eq (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2564,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31419 (m : Model) : m.v 75 = m.v 125 → ¬ 0 < v2563 m → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 1) (m.x 5) = F (m.x 3) (m.x 2) (m.x 6) := (perm315 m).symm.trans (h0.trans (perm326 m))
  have pair : m.x 1 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 4) (m.x 1) (m.x 5) < F (m.x 4) (m.x 2) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2563,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31420 (m : Model) : 0 < v2563 m → m.v 82 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 5) = F (m.x 4) (m.x 2) (m.x 6) := (perm415 m).symm.trans (h1.trans (perm426 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v2563,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31423 (m : Model) : m.v 82 = m.v 132 → ¬ 0 < v2564 m → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 5) = F (m.x 4) (m.x 2) (m.x 6) := (perm415 m).symm.trans (h0.trans (perm426 m))
  have pair : m.x 1 * m.x 5 < m.x 2 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 2)
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 3) (m.x 2) (m.x 6) < F (m.x 3) (m.x 1) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2564,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31431 (m : Model) : 0 < v2571 m → m.v 13 = m.v 19 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 6) = F (m.x 0) (m.x 2) (m.x 5) := (perm016 m).symm.trans (h1.trans (perm025 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2571,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31446 (m : Model) : 0 < v2575 m → m.v 83 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 6) = F (m.x 4) (m.x 2) (m.x 5) := (perm416 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2575,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31447 (m : Model) : 0 < v2573 m → m.v 83 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 6) = F (m.x 4) (m.x 2) (m.x 5) := (perm416 m).symm.trans (h1.trans (perm425 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v2573,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31454 (m : Model) : m.hi 482 → ¬ 0 < v2576 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 5 * m.x 6 * m.x 2 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v2576,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31455 (m : Model) : ¬ m.hi 482 → ¬ 0 < v2577 m → False := by
  intro h0 h1
  have quart : m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 5 * m.x 6 * m.x 2 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v2577,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31456 (m : Model) : m.hi 482 → ¬ 0 < v2578 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 2 * m.x 6 * m.x 5 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2578,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31460 (m : Model) : m.hi 482 → ¬ 0 < v2582 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 6 * m.x 5 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2582,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31464 (m : Model) : m.hi 482 → ¬ 0 < v2586 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 2 * m.x 6 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2586,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31466 (m : Model) : m.hi 523 → ¬ 0 < v2588 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 := h0
  have row := input_qpos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v2588,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31474 (m : Model) : 0 < v2594 m → m.v 66 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 3) = F (m.x 2) (m.x 4) (m.x 5) := (perm213 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2594,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31475 (m : Model) : 0 < v2596 m → m.v 66 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 3) = F (m.x 2) (m.x 4) (m.x 5) := (perm213 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2596,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31488 (m : Model) : 0 < v2602 m → m.v 67 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 4) = F (m.x 2) (m.x 3) (m.x 5) := (perm214 m).symm.trans (h1.trans (perm235 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2602,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31489 (m : Model) : 0 < v2604 m → m.v 67 = m.v 124 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 4) = F (m.x 2) (m.x 3) (m.x 5) := (perm214 m).symm.trans (h1.trans (perm235 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2604,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31496 (m : Model) : 0 < v2606 m → m.outer 523 → False := by
  intro h0 h1
  have pair : m.x 3 * m.x 4 ≤ m.x 1 * m.x 5 := h1.le
  have row := input_pair_le (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) pair
  have denied := h0
  simp only [v2606,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31500 (m : Model) : 0 < v2608 m → m.hi 523 → ¬ m.outer 523 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 := h1
  have quart_order : 1 < m.x 1 * m.x 5 * m.x 3 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 5 ≤ m.x 3 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 1) (m.x 5) ≤ SevenLogWeights.w (m.x 3) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2608,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31518 (m : Model) : 0 < v2615 m → m.v 90 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm615 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2615,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31519 (m : Model) : 0 < v2613 m → m.v 90 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 1) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm615 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2613,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31528 (m : Model) : m.hi 523 → ¬ 0 < v2618 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 3 * m.x 5 * m.x 4 * m.x 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2618,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31532 (m : Model) : m.hi 523 → ¬ 0 < v2622 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 1 * m.x 5 * m.x 4 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2622,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31538 (m : Model) : m.hi 524 → ¬ 0 < v2628 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 := h0
  have row := input_qpos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2628,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31554 (m : Model) : m.hi 524 → ¬ 0 < v2638 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 4 * m.x 3 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 4 < m.x 3 * m.x 6 := lt_prod (m.ord (by decide : (1:Fin 7) < 3)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 3)
  have row : SevenLogWeights.w (m.x 1) (m.x 4) < SevenLogWeights.w (m.x 3) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2638,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31560 (m : Model) : 0 < v2642 m → m.v 67 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 4) = F (m.x 2) (m.x 3) (m.x 6) := (perm214 m).symm.trans (h1.trans (perm236 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2642,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31572 (m : Model) : 0 < v2648 m → m.hi 524 → ¬ m.outer 524 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 := h1
  have quart_order : 1 < m.x 1 * m.x 6 * m.x 3 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 6 ≤ m.x 3 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 1) (m.x 6) ≤ SevenLogWeights.w (m.x 3) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2648,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31590 (m : Model) : 0 < v2655 m → m.v 90 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 1) (m.x 6) = F (m.x 5) (m.x 3) (m.x 4) := (perm516 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2655,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
