import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c29634 (m : Model) : m.outer 66 → m.v 25 = m.v 67 → ¬ 0 < v1573 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 2) := (perm403 m).symm.trans (h1.trans (perm412 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h0
  have ords := (m.ord (by decide : (4:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 1) (m.x 2) < F (m.x 6) (m.x 0) (m.x 3) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).1).mpr
    apply mul_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) tri
  have denied := not_lt.mp h2
  simp only [v1573,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29636 (m : Model) : m.v 25 = m.v 67 → ¬ m.outer 66 → ¬ 0 < v1574 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 2) := (perm403 m).symm.trans (h0.trans (perm412 m))
  have pair : m.x 0 * m.x 3 < m.x 1 * m.x 2 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (4:Fin 7) < 5))
  have tri : F (m.x 5) (m.x 0) (m.x 3) < F (m.x 5) (m.x 1) (m.x 2) := by
    apply ((other_anchor_iff (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) tri
  have denied := not_lt.mp h2
  simp only [v1574,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29637 (m : Model) : m.v 25 = m.v 67 → ¬ m.outer 66 → ¬ 0 < v1575 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 2) := (perm403 m).symm.trans (h0.trans (perm412 m))
  have pair : m.x 0 * m.x 3 < m.x 1 * m.x 2 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (4:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 0) (m.x 3) < F (m.x 6) (m.x 1) (m.x 2) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) tri
  have denied := not_lt.mp h2
  simp only [v1575,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29638 (m : Model) : 0 < v1574 m → m.v 26 = m.v 68 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 2) := (perm503 m).symm.trans (h1.trans (perm512 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1574,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29639 (m : Model) : 0 < v1572 m → m.v 26 = m.v 68 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 2) := (perm503 m).symm.trans (h1.trans (perm512 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1572,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29640 (m : Model) : m.v 26 = m.v 68 → m.outer 66 → ¬ 0 < v1569 m → False := by
  intro h0 h1 h2
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h1
  have row := input_pair_lt (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) pair
  have denied := not_lt.mp h2
  simp only [v1569,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29641 (m : Model) : m.v 26 = m.v 68 → m.outer 66 → ¬ 0 < v1570 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 2) := (perm503 m).symm.trans (h0.trans (perm512 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h1
  have ords := (m.ord (by decide : (4:Fin 7) < 5))
  have tri : F (m.x 4) (m.x 0) (m.x 3) < F (m.x 4) (m.x 1) (m.x 2) := by
    apply ((other_anchor_iff (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).2).mpr
    apply mul_neg_of_neg_of_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) tri
  have denied := not_lt.mp h2
  simp only [v1570,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29642 (m : Model) : m.v 26 = m.v 68 → m.outer 66 → ¬ 0 < v1573 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 2) := (perm503 m).symm.trans (h0.trans (perm512 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h1
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 1) (m.x 2) < F (m.x 6) (m.x 0) (m.x 3) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).1).mpr
    apply mul_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) tri
  have denied := not_lt.mp h2
  simp only [v1573,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29645 (m : Model) : m.v 26 = m.v 68 → ¬ m.outer 66 → ¬ 0 < v1575 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 2) := (perm503 m).symm.trans (h0.trans (perm512 m))
  have pair : m.x 0 * m.x 3 < m.x 1 * m.x 2 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 0) (m.x 3) < F (m.x 6) (m.x 1) (m.x 2) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) tri
  have denied := not_lt.mp h2
  simp only [v1575,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29646 (m : Model) : 0 < v1575 m → m.v 27 = m.v 69 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 3) = F (m.x 6) (m.x 1) (m.x 2) := (perm603 m).symm.trans (h1.trans (perm612 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1575,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29647 (m : Model) : 0 < v1573 m → m.v 27 = m.v 69 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 3) = F (m.x 6) (m.x 1) (m.x 2) := (perm603 m).symm.trans (h1.trans (perm612 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1573,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29650 (m : Model) : m.v 27 = m.v 69 → m.outer 66 → ¬ 0 < v1574 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 6) (m.x 0) (m.x 3) = F (m.x 6) (m.x 1) (m.x 2) := (perm603 m).symm.trans (h0.trans (perm612 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h1
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 5) (m.x 0) (m.x 3) < F (m.x 5) (m.x 1) (m.x 2) := by
    apply ((other_anchor_iff (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).2).mpr
    apply mul_neg_of_neg_of_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) tri
  have denied := not_lt.mp h2
  simp only [v1574,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29655 (m : Model) : ¬ m.hi 66 → ¬ 0 < v1577 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 3 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1577,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29674 (m : Model) : 0 < v1594 m → m.v 12 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 2) (m.x 4) := (perm501 m).symm.trans (h1.trans (perm524 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v1594,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29675 (m : Model) : 0 < v1596 m → m.v 12 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 2) (m.x 4) := (perm501 m).symm.trans (h1.trans (perm524 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v1596,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29677 (m : Model) : m.v 12 = m.v 131 → ¬ 0 < v1595 m → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 2) (m.x 4) := (perm501 m).symm.trans (h0.trans (perm524 m))
  have pair : m.x 0 * m.x 1 < m.x 2 * m.x 4 := lt_prod (m.ord (by decide : (0:Fin 7) < 2)) (m.ord (by decide : (1:Fin 7) < 4)) (m.hp 1) (m.hp 2)
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 0) (m.x 1) < F (m.x 6) (m.x 2) (m.x 4) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v1595,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29679 (m : Model) : 0 < v1597 m → m.v 13 = m.v 132 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 2) (m.x 4) := (perm601 m).symm.trans (h1.trans (perm624 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) eql
  have denied := h0
  simp only [v1597,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29692 (m : Model) : 0 < v1603 m → m.v 20 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 2) = F (m.x 6) (m.x 1) (m.x 4) := (perm602 m).symm.trans (h1.trans (perm614 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1603,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29693 (m : Model) : 0 < v1605 m → m.v 20 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 2) = F (m.x 6) (m.x 1) (m.x 4) := (perm602 m).symm.trans (h1.trans (perm614 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1605,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29695 (m : Model) : m.v 20 = m.v 83 → ¬ 0 < v1604 m → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 2) = F (m.x 6) (m.x 1) (m.x 4) := (perm602 m).symm.trans (h0.trans (perm614 m))
  have pair : m.x 0 * m.x 2 < m.x 1 * m.x 4 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (2:Fin 7) < 4)) (m.hp 2) (m.hp 1)
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 5) (m.x 1) (m.x 4) < F (m.x 5) (m.x 0) (m.x 2) := by
    apply ((other_anchor_iff (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) tri
  have denied := not_lt.mp h1
  simp only [v1604,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29699 (m : Model) : 0 < v1609 m → ¬ m.outer 67 → False := by
  intro h0 h1
  have pair : m.x 0 * m.x 4 ≤ m.x 1 * m.x 2 := not_lt.mp h1
  have row := input_pair_le (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) pair
  have denied := h0
  simp only [v1609,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29710 (m : Model) : 0 < v1614 m → m.v 33 = m.v 68 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 4) = F (m.x 5) (m.x 1) (m.x 2) := (perm504 m).symm.trans (h1.trans (perm512 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1614,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29711 (m : Model) : 0 < v1612 m → m.v 33 = m.v 68 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 4) = F (m.x 5) (m.x 1) (m.x 2) := (perm504 m).symm.trans (h1.trans (perm512 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1612,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29714 (m : Model) : m.v 33 = m.v 68 → m.outer 67 → ¬ 0 < v1613 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 5) (m.x 0) (m.x 4) = F (m.x 5) (m.x 1) (m.x 2) := (perm504 m).symm.trans (h0.trans (perm512 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 4 := h1
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 1) (m.x 2) < F (m.x 6) (m.x 0) (m.x 4) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) eql).1).mpr
    apply mul_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) tri
  have denied := not_lt.mp h2
  simp only [v1613,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29750 (m : Model) : 0 < v1635 m → m.v 13 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 2) (m.x 5) := (perm601 m).symm.trans (h1.trans (perm625 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v1635,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29751 (m : Model) : 0 < v1637 m → m.v 13 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 2) (m.x 5) := (perm601 m).symm.trans (h1.trans (perm625 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) eql
  have denied := h0
  simp only [v1637,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29760 (m : Model) : 0 < v1642 m → m.v 18 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 2) = F (m.x 4) (m.x 1) (m.x 5) := (perm402 m).symm.trans (h1.trans (perm415 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1642,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29761 (m : Model) : 0 < v1644 m → m.v 18 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 2) = F (m.x 4) (m.x 1) (m.x 5) := (perm402 m).symm.trans (h1.trans (perm415 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1644,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29782 (m : Model) : 0 < v1654 m → m.v 33 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 5) = F (m.x 4) (m.x 1) (m.x 2) := (perm405 m).symm.trans (h1.trans (perm412 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1654,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29799 (m : Model) : ¬ m.hi 68 → ¬ 0 < v1657 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 2 * m.x 5 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1657,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
