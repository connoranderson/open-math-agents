import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c30187 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1879 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 0 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 4 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 1)
  have row : SevenLogWeights.w (m.x 1) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 4) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1879,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30188 (m : Model) : 0 < v1880 m → m.v 18 = m.v 69 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 6) := (perm204 m).symm.trans (h1.trans (perm216 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1880,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30189 (m : Model) : 0 < v1881 m → m.v 18 = m.v 69 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 6) := (perm204 m).symm.trans (h1.trans (perm216 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1881,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30190 (m : Model) : m.v 18 = m.v 69 → ¬ 0 < v1882 m → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 4) = F (m.x 2) (m.x 1) (m.x 6) := (perm204 m).symm.trans (h0.trans (perm216 m))
  have pair : m.x 0 * m.x 4 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 1)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 3) (m.x 0) (m.x 4) < F (m.x 3) (m.x 1) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1882,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30192 (m : Model) : 0 < v1882 m → m.v 25 = m.v 76 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 1) (m.x 6) := (perm304 m).symm.trans (h1.trans (perm316 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1882,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30193 (m : Model) : 0 < v1884 m → m.v 25 = m.v 76 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 1) (m.x 6) := (perm304 m).symm.trans (h1.trans (perm316 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1884,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30194 (m : Model) : m.v 25 = m.v 76 → ¬ 0 < v1881 m → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 4) = F (m.x 3) (m.x 1) (m.x 6) := (perm304 m).symm.trans (h0.trans (perm316 m))
  have pair : m.x 0 * m.x 4 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 6)) (m.hp 4) (m.hp 1)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 2) (m.x 1) (m.x 6) < F (m.x 2) (m.x 0) (m.x 4) := by
    apply ((other_anchor_iff (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 0) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v1881,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30206 (m : Model) : 0 < v1890 m → m.v 20 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 6) = F (m.x 2) (m.x 1) (m.x 4) := (perm206 m).symm.trans (h1.trans (perm214 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1890,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30207 (m : Model) : 0 < v1891 m → m.v 20 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 6) = F (m.x 2) (m.x 1) (m.x 4) := (perm206 m).symm.trans (h1.trans (perm214 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 4) eql
  have denied := h0
  simp only [v1891,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30230 (m : Model) : m.hi 83 → ¬ 0 < v1896 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 4 * m.x 6 * m.x 1 * m.x 0 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1896,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30231 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1897 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 4 * m.x 6 * m.x 1 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).mpr quart_order
  have row := input_tri_lt (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1897,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30235 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1901 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 4 * m.x 6 * m.x 0 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 0) tri
  have denied := not_lt.mp h1
  simp only [v1901,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30237 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1903 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 6 * m.x 4 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 4))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 1) tri
  have denied := not_lt.mp h1
  simp only [v1903,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30240 (m : Model) : m.hi 83 → ¬ 0 < v1906 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 1 * m.x 6 * m.x 4 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1906,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30241 (m : Model) : ¬ m.hi 83 → ¬ 0 < v1907 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 1 * m.x 6 * m.x 4 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have tri := (replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 6))).mpr quart_order
  have row := input_tri_lt (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 4) tri
  have denied := not_lt.mp h1
  simp only [v1907,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30242 (m : Model) : m.hi 90 → ¬ 0 < v1908 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have row := input_qpos (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v1908,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30243 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1909 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) quart
  have denied := not_lt.mp h1
  simp only [v1909,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c30244 (m : Model) : m.hi 90 → ¬ 0 < v1910 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 1 < m.x 5 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 5)) (m.ord (by decide : (1:Fin 7) < 6)) (m.hp 1) (m.hp 5)
  have row : SevenLogWeights.w (m.x 0) (m.x 1) < SevenLogWeights.w (m.x 5) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1910,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30245 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1911 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 5 * m.x 6 * m.x 0 * m.x 1 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 1 < m.x 5 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 5)) (m.ord (by decide : (1:Fin 7) < 6)) (m.hp 1) (m.hp 5)
  have row : SevenLogWeights.w (m.x 5) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 1) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1911,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30247 (m : Model) : 0 < v1913 m → m.v 9 = m.v 139 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 1) = F (m.x 2) (m.x 5) (m.x 6) := (perm201 m).symm.trans (h1.trans (perm256 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v1913,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30250 (m : Model) : 0 < v1914 m → m.v 10 = m.v 188 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 1) = F (m.x 3) (m.x 5) (m.x 6) := (perm301 m).symm.trans (h1.trans (perm356 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v1914,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30251 (m : Model) : 0 < v1916 m → m.v 10 = m.v 188 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 1) = F (m.x 3) (m.x 5) (m.x 6) := (perm301 m).symm.trans (h1.trans (perm356 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v1916,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30254 (m : Model) : 0 < v1915 m → m.v 11 = m.v 237 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 1) = F (m.x 4) (m.x 5) (m.x 6) := (perm401 m).symm.trans (h1.trans (perm456 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) eql
  have denied := h0
  simp only [v1915,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30258 (m : Model) : m.hi 90 → ¬ 0 < v1918 m → False := by
  intro h0 h1
  have quart : 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 := h0
  have quart_order : 1 < m.x 0 * m.x 5 * m.x 1 * m.x 6 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 1)
  have row : SevenLogWeights.w (m.x 0) (m.x 5) < SevenLogWeights.w (m.x 1) (m.x 6) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6)).mpr
    apply mul_pos <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1918,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30259 (m : Model) : ¬ m.hi 90 → ¬ 0 < v1919 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 6 * m.x 0 * m.x 5 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 1)
  have row : SevenLogWeights.w (m.x 1) (m.x 6) < SevenLogWeights.w (m.x 0) (m.x 5) := by
    apply (SevenLogWeights.weight_lt_iff (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5)).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [pair,quart_order]
  have denied := not_lt.mp h1
  simp only [v1919,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30260 (m : Model) : 0 < v1920 m → m.v 19 = m.v 69 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 5) = F (m.x 2) (m.x 1) (m.x 6) := (perm205 m).symm.trans (h1.trans (perm216 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1920,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30261 (m : Model) : 0 < v1921 m → m.v 19 = m.v 69 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 5) = F (m.x 2) (m.x 1) (m.x 6) := (perm205 m).symm.trans (h1.trans (perm216 m))
  have row := input_tri_eq (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1921,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30262 (m : Model) : m.v 19 = m.v 69 → ¬ 0 < v1922 m → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 0) (m.x 5) = F (m.x 2) (m.x 1) (m.x 6) := (perm205 m).symm.trans (h0.trans (perm216 m))
  have pair : m.x 0 * m.x 5 < m.x 1 * m.x 6 := lt_prod (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6)) (m.hp 5) (m.hp 1)
  have ords := (m.ord (by decide : (2:Fin 7) < 3))
  have tri : F (m.x 3) (m.x 0) (m.x 5) < F (m.x 3) (m.x 1) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) tri
  have denied := not_lt.mp h1
  simp only [v1922,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30264 (m : Model) : 0 < v1922 m → m.v 26 = m.v 76 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 1) (m.x 6) := (perm305 m).symm.trans (h1.trans (perm316 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1922,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c30265 (m : Model) : 0 < v1924 m → m.v 26 = m.v 76 → False := by
  intro h0 h1
  have eql : F (m.x 3) (m.x 0) (m.x 5) = F (m.x 3) (m.x 1) (m.x 6) := (perm305 m).symm.trans (h1.trans (perm316 m))
  have row := input_tri_eq (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) eql
  have denied := h0
  simp only [v1924,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
