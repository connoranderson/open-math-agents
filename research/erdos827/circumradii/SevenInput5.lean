import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30025 (m : Model) : ¬ m.hi 75 → ¬ 0 < v1787 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 1 * m.x 5 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 3) tri
  have denied := not_lt.mp h1
  simp only [v1787,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30034 (m : Model) : 0 < v1794 m → m.v 11 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 1) = F (m.x 4) (m.x 3) (m.x 6) := (perm401 m).symm.trans (h1.trans (perm436 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v1794,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30035 (m : Model) : 0 < v1796 m → m.v 11 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 1) = F (m.x 4) (m.x 3) (m.x 6) := (perm401 m).symm.trans (h1.trans (perm436 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v1796,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30038 (m : Model) : 0 < v1795 m → m.v 12 = m.v 188 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 3) (m.x 6) := (perm501 m).symm.trans (h1.trans (perm536 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) eql
  have denied := h0
  simp only [v1795,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30041 (m : Model) : m.v 12 = m.v 188 → ¬ 0 < v1796 m → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 3) (m.x 6) := (perm501 m).symm.trans (h0.trans (perm536 m))
  have pair : m.x 0 * m.x 1 < m.x 3 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 3)) (m.ord (by decide : (1:Fin 7) < 6)) (m.hp 1) (m.hp 3)
  have ords := (m.ord (by decide : (4:Fin 7) < 5))
  have tri : F (m.x 4) (m.x 3) (m.x 6) < F (m.x 4) (m.x 0) (m.x 1) := by
    apply ((other_anchor_iff (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1796,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30062 (m : Model) : 0 < v1810 m → m.v 20 = m.v 66 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 6) = F (m.x 2) (m.x 1) (m.x 3) := (perm206 m).symm.trans (h1.trans (perm213 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 3) eql
  have denied := h0
  simp only [v1810,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30087 (m : Model) : ¬ m.hi 76 → ¬ 0 < v1817 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 3 * m.x 6 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1817,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30101 (m : Model) : ¬ m.hi 82 → ¬ 0 < v1831 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 5 * m.x 0 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 1 < m.x 4 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 4)) (m.ord (by decide : (1:Fin 7) < 5)) (m.hp 1) (m.hp 4)
  have row : SevenLogWeights.w (m.x 4) (m.x 5) < SevenLogWeights.w (m.x 0) (m.x 1) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1831,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30110 (m : Model) : 0 < v1835 m → m.v 13 = m.v 237 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 1) = F (m.x 6) (m.x 4) (m.x 5) := (perm601 m).symm.trans (h1.trans (perm645 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v1835,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30115 (m : Model) : ¬ m.hi 82 → ¬ 0 < v1839 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 5 * m.x 0 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 1 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 1)
  have row : SevenLogWeights.w (m.x 1) (m.x 5) < SevenLogWeights.w (m.x 0) (m.x 4) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1839,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30117 (m : Model) : 0 < v1841 m → m.v 18 = m.v 68 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 5) := (perm204 m).symm.trans (h1.trans (perm215 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1841,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30118 (m : Model) : m.v 18 = m.v 68 → ¬ 0 < v1842 m → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 5) := (perm204 m).symm.trans (h0.trans (perm215 m))
  have pair : m.x 0 * m.x 4 < m.x 1 * m.x 5 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 5)) (m.hp 4) (m.hp 1)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 3) (m.x 0) (m.x 4) < F (m.x 3) (m.x 1) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v1842,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30120 (m : Model) : 0 < v1842 m → m.v 25 = m.v 75 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 1) (m.x 5) := (perm304 m).symm.trans (h1.trans (perm315 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1842,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30121 (m : Model) : 0 < v1844 m → m.v 25 = m.v 75 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 1) (m.x 5) := (perm304 m).symm.trans (h1.trans (perm315 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1844,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30124 (m : Model) : 0 < v1843 m → m.v 34 = m.v 90 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 4) = F (m.x 6) (m.x 1) (m.x 5) := (perm604 m).symm.trans (h1.trans (perm615 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) eql
  have denied := h0
  simp only [v1843,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30134 (m : Model) : 0 < v1850 m → m.v 19 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 5) = F (m.x 2) (m.x 1) (m.x 4) := (perm205 m).symm.trans (h1.trans (perm214 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1850,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30135 (m : Model) : 0 < v1851 m → m.v 19 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 5) = F (m.x 2) (m.x 1) (m.x 4) := (perm205 m).symm.trans (h1.trans (perm214 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1851,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30151 (m : Model) : 0 < v1853 m → m.v 41 = m.v 83 → False := by
  intro h0 h1
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 1) (m.x 4) := (perm605 m).symm.trans (h1.trans (perm614 m))
  have row := input_tri_eq (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1853,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30155 (m : Model) : m.v 41 = m.v 83 → ¬ m.outer 82 → ¬ 0 < v1846 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 6) (m.x 0) (m.x 5) = F (m.x 6) (m.x 1) (m.x 4) := (perm605 m).symm.trans (h0.trans (perm614 m))
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 4 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have row := input_pair_lt (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) pair
  have denied := not_lt.mp h2
  simp only [v1846,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30159 (m : Model) : ¬ m.hi 82 → ¬ 0 < v1857 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 5 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1857,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30165 (m : Model) : ¬ m.hi 82 → ¬ 0 < v1863 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 5 * m.x 4 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1863,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30167 (m : Model) : ¬ m.hi 82 → ¬ 0 < v1865 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 4 * m.x 5 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1865,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30168 (m : Model) : m.hi 82 → ¬ 0 < v1866 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 := h0
  have quart_order : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) tri
  have denied := not_lt.mp h1
  simp only [v1866,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30169 (m : Model) : ¬ m.hi 82 → ¬ 0 < v1867 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 1 * m.x 5 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v1867,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30171 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1869 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v1869,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30173 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1871 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 6 * m.x 0 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 1 < m.x 4 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 4)) (m.ord (by decide : (1:Fin 7) < 6)) (m.hp 1) (m.hp 4)
  have row : SevenLogWeights.w (m.x 4) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 1) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1871,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30176 (m : Model) : m.v 9 = m.v 132 → ¬ 0 < v1874 m → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 1) = F (m.x 2) (m.x 4) (m.x 6) := (perm201 m).symm.trans (h0.trans (perm246 m))
  have pair : m.x 0 * m.x 1 < m.x 4 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 4)) (m.ord (by decide : (1:Fin 7) < 6)) (m.hp 1) (m.hp 4)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 3) (m.x 0) (m.x 1) < F (m.x 3) (m.x 4) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1874,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30179 (m : Model) : 0 < v1876 m → m.v 10 = m.v 181 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 1) = F (m.x 3) (m.x 4) (m.x 6) := (perm301 m).symm.trans (h1.trans (perm346 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v1876,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30182 (m : Model) : 0 < v1875 m → m.v 12 = m.v 237 → False := by
  intro h0 h1
  have eql : F (m.x 5) (m.x 0) (m.x 1) = F (m.x 5) (m.x 4) (m.x 6) := (perm501 m).symm.trans (h1.trans (perm546 m))
  have row := input_tri_eq (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) eql
  have denied := h0
  simp only [v1875,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30186 (m : Model) : m.hi 83 → ¬ 0 < v1878 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 4 * m.x 1 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 1)
  have row : SevenLogWeights.w (m.x 0) (m.x 4) < SevenLogWeights.w (m.x 1) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1878,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
