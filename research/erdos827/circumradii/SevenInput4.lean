import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c29801 (m : Model) : ¬ m.hi 68 → ¬ 0 < v1659 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 5 * m.x 2 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1659,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29822 (m : Model) : 0 < v1675 m → m.v 12 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 2) (m.x 6) := (perm501 m).symm.trans (h1.trans (perm526 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v1675,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29823 (m : Model) : 0 < v1677 m → m.v 12 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 2) (m.x 6) := (perm501 m).symm.trans (h1.trans (perm526 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) eql
  have denied := h0
  simp only [v1677,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29836 (m : Model) : 0 < v1683 m → m.v 19 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 2) = F (m.x 5) (m.x 1) (m.x 6) := (perm502 m).symm.trans (h1.trans (perm516 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1683,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29843 (m : Model) : 0 < v1689 m → ¬ m.outer 69 → False := by
  intro h0 h1
  have pair : m.x 0 * m.x 6 ≤ m.x 1 * m.x 2 := not_lt.mp h1
  have row := input_pair_le (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) pair
  have denied := h0
  simp only [v1689,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29846 (m : Model) : 0 < v1690 m → m.v 27 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 6) = F (m.x 3) (m.x 1) (m.x 2) := (perm306 m).symm.trans (h1.trans (perm312 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1690,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29849 (m : Model) : m.outer 69 → m.v 27 = m.v 66 → ¬ 0 < v1692 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 3) (m.x 0) (m.x 6) = F (m.x 3) (m.x 1) (m.x 2) := (perm306 m).symm.trans (h1.trans (perm312 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 6 := h0
  have ords := (m.ord (by decide : (3:Fin 7) < 4))
  have tri : F (m.x 4) (m.x 1) (m.x 2) < F (m.x 4) (m.x 0) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) eql).1).mpr
    apply mul_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v1692,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29854 (m : Model) : 0 < v1694 m → m.v 34 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 6) = F (m.x 4) (m.x 1) (m.x 2) := (perm406 m).symm.trans (h1.trans (perm412 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1694,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29855 (m : Model) : 0 < v1692 m → m.v 34 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 6) = F (m.x 4) (m.x 1) (m.x 2) := (perm406 m).symm.trans (h1.trans (perm412 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1692,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29877 (m : Model) : ¬ m.hi 69 → ¬ 0 < v1703 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 6 * m.x 2 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1703,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29890 (m : Model) : 0 < v1714 m → m.v 12 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 3) (m.x 4) := (perm501 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1714,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29891 (m : Model) : 0 < v1716 m → m.v 12 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 3) (m.x 4) := (perm501 m).symm.trans (h1.trans (perm534 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1716,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29894 (m : Model) : 0 < v1715 m → m.v 13 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 3) (m.x 4) := (perm601 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1715,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29895 (m : Model) : 0 < v1717 m → m.v 13 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 3) (m.x 4) := (perm601 m).symm.trans (h1.trans (perm634 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) eql
  have denied := h0
  simp only [v1717,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29904 (m : Model) : 0 < v1722 m → m.v 26 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 4) := (perm503 m).symm.trans (h1.trans (perm514 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1722,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29905 (m : Model) : 0 < v1724 m → m.v 26 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 4) := (perm503 m).symm.trans (h1.trans (perm514 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1724,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29907 (m : Model) : m.v 26 = m.v 82 → ¬ 0 < v1723 m → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 3) = F (m.x 5) (m.x 1) (m.x 4) := (perm503 m).symm.trans (h0.trans (perm514 m))
  have pair : m.x 0 * m.x 3 < m.x 1 * m.x 4 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (3:Fin 7) < 4)) (m.hp 3) (m.hp 1)
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 6) (m.x 0) (m.x 3) < F (m.x 6) (m.x 1) (m.x 4) := by
    apply ((other_anchor_iff (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v1723,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29909 (m : Model) : 0 < v1725 m → m.v 27 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 3) = F (m.x 6) (m.x 1) (m.x 4) := (perm603 m).symm.trans (h1.trans (perm614 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1725,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29911 (m : Model) : m.v 27 = m.v 83 → ¬ 0 < v1724 m → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 3) = F (m.x 6) (m.x 1) (m.x 4) := (perm603 m).symm.trans (h0.trans (perm614 m))
  have pair : m.x 0 * m.x 3 < m.x 1 * m.x 4 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (3:Fin 7) < 4)) (m.hp 3) (m.hp 1)
  have ords := (m.ord (by decide : (5:Fin 7) < 6))
  have tri : F (m.x 5) (m.x 1) (m.x 4) < F (m.x 5) (m.x 0) (m.x 3) := by
    apply ((other_anchor_iff (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v1724,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29918 (m : Model) : 0 < v1730 m → m.v 18 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 3) := (perm204 m).symm.trans (h1.trans (perm213 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 3) eql
  have denied := h0
  simp only [v1730,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29919 (m : Model) : 0 < v1731 m → m.v 18 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 3) := (perm204 m).symm.trans (h1.trans (perm213 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 3) eql
  have denied := h0
  simp only [v1731,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29920 (m : Model) : m.outer 74 → m.v 18 = m.v 66 → ¬ 0 < v1729 m → False := by
  intro h0 h1 h2
  have pair : m.x 1 * m.x 3 < m.x 0 * m.x 4 := h0
  have row := input_pair_lt (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) pair
  have denied := not_lt.mp h2
  simp only [v1729,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29962 (m : Model) : 0 < v1754 m → m.v 11 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 1) = F (m.x 4) (m.x 3) (m.x 5) := (perm401 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v1754,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29963 (m : Model) : 0 < v1756 m → m.v 11 = m.v 180 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 1) = F (m.x 4) (m.x 3) (m.x 5) := (perm401 m).symm.trans (h1.trans (perm435 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v1756,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29966 (m : Model) : 0 < v1755 m → m.v 13 = m.v 188 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 3) (m.x 5) := (perm601 m).symm.trans (h1.trans (perm635 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) eql
  have denied := h0
  simp only [v1755,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29976 (m : Model) : 0 < v1762 m → m.v 25 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 5) := (perm403 m).symm.trans (h1.trans (perm415 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1762,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29977 (m : Model) : 0 < v1764 m → m.v 25 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 5) := (perm403 m).symm.trans (h1.trans (perm415 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1764,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29990 (m : Model) : 0 < v1770 m → m.v 19 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 5) = F (m.x 2) (m.x 1) (m.x 3) := (perm205 m).symm.trans (h1.trans (perm213 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 3) eql
  have denied := h0
  simp only [v1770,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30015 (m : Model) : ¬ m.hi 75 → ¬ 0 < v1777 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 3 * m.x 5 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1777,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30021 (m : Model) : ¬ m.hi 75 → ¬ 0 < v1783 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 5 * m.x 3 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 3))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1783,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
