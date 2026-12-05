import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c32078 (m : Model) : 0 < v2930 m → m.v 27 = m.v 33 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 3) (m.x 6) = F (m.x 0) (m.x 4) (m.x 5) := (perm036 m).symm.trans (h1.trans (perm045 m))
  have row := input_tri_eq (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2930,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32079 (m : Model) : 0 < v2931 m → m.v 27 = m.v 33 → False := by
  intro h0 h1
  have eql : F (m.x 0) (m.x 3) (m.x 6) = F (m.x 0) (m.x 4) (m.x 5) := (perm036 m).symm.trans (h1.trans (perm045 m))
  have row := input_tri_eq (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2931,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32081 (m : Model) : m.outer 1266 → m.v 27 = m.v 33 → ¬ 0 < v2932 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 0) (m.x 3) (m.x 6) = F (m.x 0) (m.x 4) (m.x 5) := (perm036 m).symm.trans (h1.trans (perm045 m))
  have pair : m.x 4 * m.x 5 < m.x 3 * m.x 6 := h0
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 1) (m.x 4) (m.x 5) < F (m.x 1) (m.x 3) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).1).mpr
    apply mul_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v2932,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32084 (m : Model) : m.v 27 = m.v 33 → ¬ m.outer 1266 → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 0) (m.x 3) (m.x 6) = F (m.x 0) (m.x 4) (m.x 5) := (perm036 m).symm.trans (h0.trans (perm045 m))
  have pair : m.x 3 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 1) (m.x 3) (m.x 6) < F (m.x 1) (m.x 4) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h2
  simp only [v2934,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32086 (m : Model) : 0 < v2934 m → m.v 76 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 3) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm136 m).symm.trans (h1.trans (perm145 m))
  have row := input_tri_eq (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2934,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32087 (m : Model) : 0 < v2932 m → m.v 76 = m.v 82 → False := by
  intro h0 h1
  have eql : F (m.x 1) (m.x 3) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm136 m).symm.trans (h1.trans (perm145 m))
  have row := input_tri_eq (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2932,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32089 (m : Model) : m.v 76 = m.v 82 → m.outer 1266 → ¬ 0 < v2930 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 1) (m.x 3) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm136 m).symm.trans (h0.trans (perm145 m))
  have pair : m.x 4 * m.x 5 < m.x 3 * m.x 6 := h1
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 0) (m.x 3) (m.x 6) < F (m.x 0) (m.x 4) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).2).mpr
    apply mul_neg_of_neg_of_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h2
  simp only [v2930,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32092 (m : Model) : m.v 76 = m.v 82 → ¬ m.outer 1266 → ¬ 0 < v2931 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 1) (m.x 3) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm136 m).symm.trans (h0.trans (perm145 m))
  have pair : m.x 3 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (0:Fin 7) < 1))
  have tri : F (m.x 0) (m.x 4) (m.x 5) < F (m.x 0) (m.x 3) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v2931,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32093 (m : Model) : m.v 76 = m.v 82 → ¬ m.outer 1266 → ¬ 0 < v2935 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 1) (m.x 3) (m.x 6) = F (m.x 1) (m.x 4) (m.x 5) := (perm136 m).symm.trans (h0.trans (perm145 m))
  have pair : m.x 3 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (1:Fin 7) < 2))
  have tri : F (m.x 2) (m.x 3) (m.x 6) < F (m.x 2) (m.x 4) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).2).mpr
    apply mul_neg_of_pos_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h2
  simp only [v2935,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32095 (m : Model) : 0 < v2933 m → m.v 125 = m.v 131 → False := by
  intro h0 h1
  have eql : F (m.x 2) (m.x 3) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm236 m).symm.trans (h1.trans (perm245 m))
  have row := input_tri_eq (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) eql
  have denied := h0
  simp only [v2933,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32097 (m : Model) : m.v 125 = m.v 131 → m.outer 1266 → ¬ 0 < v2930 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 2) (m.x 3) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm236 m).symm.trans (h0.trans (perm245 m))
  have pair : m.x 4 * m.x 5 < m.x 3 * m.x 6 := h1
  have ords := (m.ord (by decide : (0:Fin 7) < 2))
  have tri : F (m.x 0) (m.x 3) (m.x 6) < F (m.x 0) (m.x 4) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).2).mpr
    apply mul_neg_of_neg_of_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h2
  simp only [v2930,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32098 (m : Model) : m.v 125 = m.v 131 → m.outer 1266 → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 2) (m.x 3) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm236 m).symm.trans (h0.trans (perm245 m))
  have pair : m.x 4 * m.x 5 < m.x 3 * m.x 6 := h1
  have ords := (m.ord (by decide : (1:Fin 7) < 2))
  have tri : F (m.x 1) (m.x 3) (m.x 6) < F (m.x 1) (m.x 4) (m.x 5) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).2).mpr
    apply mul_neg_of_neg_of_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) tri
  have denied := not_lt.mp h2
  simp only [v2934,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32099 (m : Model) : m.v 125 = m.v 131 → ¬ m.outer 1266 → ¬ 0 < v2926 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 2) (m.x 3) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm236 m).symm.trans (h0.trans (perm245 m))
  have pair : m.x 3 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have row := input_pair_lt (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) pair
  have denied := not_lt.mp h2
  simp only [v2926,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c32100 (m : Model) : m.v 125 = m.v 131 → ¬ m.outer 1266 → ¬ 0 < v2931 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 2) (m.x 3) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm236 m).symm.trans (h0.trans (perm245 m))
  have pair : m.x 3 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (0:Fin 7) < 2))
  have tri : F (m.x 0) (m.x 4) (m.x 5) < F (m.x 0) (m.x 3) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v2931,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c32101 (m : Model) : m.v 125 = m.v 131 → ¬ m.outer 1266 → ¬ 0 < v2932 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 2) (m.x 3) (m.x 6) = F (m.x 2) (m.x 4) (m.x 5) := (perm236 m).symm.trans (h0.trans (perm245 m))
  have pair : m.x 3 * m.x 6 < m.x 4 * m.x 5 := lt_of_le_of_ne (not_lt.mp h1)
    (collision_products_ne (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) eql)
  have ords := (m.ord (by decide : (1:Fin 7) < 2))
  have tri : F (m.x 1) (m.x 4) (m.x 5) < F (m.x 1) (m.x 3) (m.x 6) := by
    apply ((other_anchor_iff (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) eql).1).mpr
    apply mul_pos_of_neg_of_neg <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) tri
  have denied := not_lt.mp h2
  simp only [v2932,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
