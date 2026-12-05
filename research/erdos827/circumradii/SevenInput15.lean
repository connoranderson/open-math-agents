import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c31591 (m : Model) : 0 < v2653 m → m.v 90 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 1) (m.x 6) = F (m.x 5) (m.x 3) (m.x 4) := (perm516 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2653,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31606 (m : Model) : m.hi 524 → ¬ 0 < v2664 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 4 * m.x 6 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2664,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31615 (m : Model) : 0 < v2673 m → m.v 10 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 3) = F (m.x 0) (m.x 5) (m.x 6) := (perm013 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2673,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31618 (m : Model) : 0 < v2674 m → m.v 66 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 3) = F (m.x 2) (m.x 5) (m.x 6) := (perm213 m).symm.trans (h1.trans (perm256 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2674,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31619 (m : Model) : 0 < v2676 m → m.v 66 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 3) = F (m.x 2) (m.x 5) (m.x 6) := (perm213 m).symm.trans (h1.trans (perm256 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2676,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31632 (m : Model) : 0 < v2682 m → m.v 68 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 5) = F (m.x 2) (m.x 3) (m.x 6) := (perm215 m).symm.trans (h1.trans (perm236 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2682,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31633 (m : Model) : 0 < v2684 m → m.v 68 = m.v 125 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 5) = F (m.x 2) (m.x 3) (m.x 6) := (perm215 m).symm.trans (h1.trans (perm236 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v2684,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31662 (m : Model) : 0 < v2695 m → m.v 83 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 1) (m.x 6) = F (m.x 4) (m.x 3) (m.x 5) := (perm416 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2695,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31676 (m : Model) : m.hi 531 → ¬ 0 < v2702 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 6 * m.x 5 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2702,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31680 (m : Model) : m.hi 531 → ¬ 0 < v2706 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 3 * m.x 6 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2706,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31686 (m : Model) : 0 < v2712 m → m.v 11 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 4) = F (m.x 0) (m.x 5) (m.x 6) := (perm014 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2712,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31687 (m : Model) : 0 < v2713 m → m.v 11 = m.v 41 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 1) (m.x 4) = F (m.x 0) (m.x 5) (m.x 6) := (perm014 m).symm.trans (h1.trans (perm056 m))
  have row := input_tri_eq (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v2713,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31704 (m : Model) : 0 < v2722 m → m.v 68 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 5) = F (m.x 2) (m.x 4) (m.x 6) := (perm215 m).symm.trans (h1.trans (perm246 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2722,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31705 (m : Model) : 0 < v2724 m → m.v 68 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 1) (m.x 5) = F (m.x 2) (m.x 4) (m.x 6) := (perm215 m).symm.trans (h1.trans (perm246 m))
  have row := input_tri_eq (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2724,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31750 (m : Model) : m.hi 580 → ¬ 0 < v2744 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 5 * m.x 6 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2744,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31752 (m : Model) : m.hi 580 → ¬ 0 < v2746 m → False := by
  intro h0 h1
  have quart : 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 1 * m.x 4 * m.x 6 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v2746,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31754 (m : Model) : m.hi 866 → ¬ 0 < v2748 m → False := by
  intro h0 h1
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 := h0
  have row := input_qpos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) quart
  have denied := not_lt.mp h1
  simp only [v2748,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31770 (m : Model) : m.hi 866 → ¬ 0 < v2758 m → False := by
  intro h0 h1
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 2 * m.x 4 * m.x 3 * m.x 5 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 4 < m.x 3 * m.x 5 := lt_prod (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 3)
  have row : SevenLogWeights.w (m.x 2) (m.x 4) < SevenLogWeights.w (m.x 3) (m.x 5) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v2758,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31773 (m : Model) : 0 < v2761 m → m.v 18 = m.v 26 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 4) = F (m.x 0) (m.x 3) (m.x 5) := (perm024 m).symm.trans (h1.trans (perm035 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2761,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31774 (m : Model) : m.v 18 = m.v 26 → ¬ 0 < v2762 m → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 4) = F (m.x 0) (m.x 3) (m.x 5) := (perm024 m).symm.trans (h0.trans (perm035 m))
  have pair : m.x 2 * m.x 4 < m.x 3 * m.x 5 := lt_prod (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 3)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 1) (m.x 2) (m.x 4) < F (m.x 1) (m.x 3) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v2762,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31776 (m : Model) : 0 < v2762 m → m.v 67 = m.v 75 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 4) = F (m.x 1) (m.x 3) (m.x 5) := (perm124 m).symm.trans (h1.trans (perm135 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v2762,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31788 (m : Model) : 0 < v2768 m → m.hi 866 → ¬ m.outer 866 → False := by
  intro h0 h1 h2
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 := h1
  have quart_order : 1 < m.x 2 * m.x 5 * m.x 3 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 2 * m.x 5 ≤ m.x 3 * m.x 4 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 2) (m.x 5) ≤ SevenLogWeights.w (m.x 3) (m.x 4) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4)).mpr
    apply mul_nonneg <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v2768,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31806 (m : Model) : 0 < v2775 m → m.v 139 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 2) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm625 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2775,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31807 (m : Model) : 0 < v2773 m → m.v 139 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 2) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm625 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v2773,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31811 (m : Model) : m.v 139 = m.v 181 → ¬ m.outer 866 → ¬ 0 < v2766 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 6) (m.x 2) (m.x 5) = F (m.x 6) (m.x 3) (m.x 4) := (perm625 m).symm.trans (h0.trans (perm634 m))
  have pair : m.x 2 * m.x 5 < m.x 3 * m.x 4 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have row := input_pair_lt (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) pair
  have denied := not_lt.mp h2
  simp only [v2766,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31814 (m : Model) : m.hi 866 → ¬ 0 < v2776 m → False := by
  intro h0 h1
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 4 * m.x 5 * m.x 3 * m.x 2 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v2776,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31820 (m : Model) : m.hi 866 → ¬ 0 < v2782 m → False := by
  intro h0 h1
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 2 * m.x 5 * m.x 4 * m.x 3 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v2782,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31826 (m : Model) : m.hi 867 → ¬ 0 < v2788 m → False := by
  intro h0 h1
  have quart : 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 := h0
  have row := input_qpos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v2788,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c31830 (m : Model) : 0 < v2792 m → m.v 17 = m.v 34 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 2) (m.x 3) = F (m.x 0) (m.x 4) (m.x 6) := (perm023 m).symm.trans (h1.trans (perm046 m))
  have row := input_tri_eq (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2792,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c31834 (m : Model) : 0 < v2794 m → m.v 66 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 2) (m.x 3) = F (m.x 1) (m.x 4) (m.x 6) := (perm123 m).symm.trans (h1.trans (perm146 m))
  have row := input_tri_eq (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v2794,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
