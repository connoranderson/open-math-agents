import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c29567 (m : Model) : ¬ 0 < v1521 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 2) (m.ord (by decide : (4:Fin 7) < 5))).1
  have denied := not_lt.mp h0
  simp only [v1521,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29568 (m : Model) : ¬ 0 < v1522 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 3) (m.ord (by decide : (4:Fin 7) < 5))).2
  have denied := not_lt.mp h0
  simp only [v1522,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29570 (m : Model) : ¬ 0 < v1524 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).2
  have denied := not_lt.mp h0
  simp only [v1524,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29571 (m : Model) : ¬ 0 < v1525 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))).1
  have denied := not_lt.mp h0
  simp only [v1525,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29572 (m : Model) : ¬ 0 < v1526 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 5) (m.ord (by decide : (4:Fin 7) < 5))).2
  have denied := not_lt.mp h0
  simp only [v1526,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29573 (m : Model) : ¬ 0 < v1527 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 5) (m.ord (by decide : (4:Fin 7) < 5))).1
  have denied := not_lt.mp h0
  simp only [v1527,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29574 (m : Model) : ¬ 0 < v1528 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 6) (m.ord (by decide : (4:Fin 7) < 5))).2
  have denied := not_lt.mp h0
  simp only [v1528,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29575 (m : Model) : ¬ 0 < v1529 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 6) (m.ord (by decide : (4:Fin 7) < 5))).1
  have denied := not_lt.mp h0
  simp only [v1529,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29576 (m : Model) : ¬ 0 < v1530 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 4) (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5)) (m.ord (by decide : (4:Fin 7) < 5))
  have denied := not_lt.mp h0
  simp only [v1530,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29577 (m : Model) : ¬ 0 < v1531 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 4) (m.hp 5) (m.ord (by decide : (4:Fin 7) < 5)) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1531,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29578 (m : Model) : ¬ 0 < v1532 m → False := by
  intro h0
  have row := SevenLogWeights.u_lt (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1532,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29579 (m : Model) : ¬ 0 < v1533 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 0) (m.ord (by decide : (5:Fin 7) < 6))).2
  have denied := not_lt.mp h0
  simp only [v1533,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29580 (m : Model) : ¬ 0 < v1534 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 0) (m.ord (by decide : (5:Fin 7) < 6))).1
  have denied := not_lt.mp h0
  simp only [v1534,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29581 (m : Model) : ¬ 0 < v1535 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 1) (m.ord (by decide : (5:Fin 7) < 6))).2
  have denied := not_lt.mp h0
  simp only [v1535,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29585 (m : Model) : ¬ 0 < v1539 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 3) (m.ord (by decide : (5:Fin 7) < 6))).2
  have denied := not_lt.mp h0
  simp only [v1539,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29586 (m : Model) : ¬ 0 < v1540 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 3) (m.ord (by decide : (5:Fin 7) < 6))).1
  have denied := not_lt.mp h0
  simp only [v1540,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29587 (m : Model) : ¬ 0 < v1541 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 4) (m.ord (by decide : (5:Fin 7) < 6))).2
  have denied := not_lt.mp h0
  simp only [v1541,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29588 (m : Model) : ¬ 0 < v1542 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 4) (m.ord (by decide : (5:Fin 7) < 6))).1
  have denied := not_lt.mp h0
  simp only [v1542,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29589 (m : Model) : ¬ 0 < v1543 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).2
  have denied := not_lt.mp h0
  simp only [v1543,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29590 (m : Model) : ¬ 0 < v1544 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6))).1
  have denied := not_lt.mp h0
  simp only [v1544,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29591 (m : Model) : ¬ 0 < v1545 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 5) (m.hp 6) (m.ord (by decide : (5:Fin 7) < 6))).2
  have denied := not_lt.mp h0
  simp only [v1545,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29593 (m : Model) : ¬ 0 < v1547 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 5) (m.hp 5) (m.ord (by decide : (5:Fin 7) < 6)) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1547,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29595 (m : Model) : ¬ m.hi 66 → ¬ 0 < v1549 m → False := by
  intro h0 h1
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 := lt_of_le_of_ne (not_lt.mp h0)
    (m.nu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have row := input_qneg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) quart
  have denied := not_lt.mp h1
  simp only [v1549,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29624 (m : Model) : 0 < v1566 m → m.outer 66 → False := by
  intro h0 h1
  have pair : m.x 1 * m.x 2 ≤ m.x 0 * m.x 3 := h1.le
  have row := input_pair_le (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) pair
  have denied := h0
  simp only [v1566,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29626 (m : Model) : 0 < v1568 m → m.outer 66 → ¬ m.hi 66 → False := by
  intro h0 h1 h2
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 := lt_of_le_of_ne (not_lt.mp h2)
    (m.nu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 0 * m.x 3 * m.x 1 * m.x 2 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 1 * m.x 2 ≤ m.x 0 * m.x 3 := h1.le
  have row : SevenLogWeights.w (m.x 0) (m.x 3) ≤ SevenLogWeights.w (m.x 1) (m.x 2) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v1568,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29627 (m : Model) : 0 < v1569 m → ¬ m.outer 66 → False := by
  intro h0 h1
  have pair : m.x 0 * m.x 3 ≤ m.x 1 * m.x 2 := not_lt.mp h1
  have row := input_pair_le (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) pair
  have denied := h0
  simp only [v1569,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29629 (m : Model) : 0 < v1567 m → ¬ m.hi 66 → ¬ m.outer 66 → False := by
  intro h0 h1 h2
  have quart : m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 := lt_of_le_of_ne (not_lt.mp h1)
    (m.nu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have quart_order : m.x 1 * m.x 2 * m.x 0 * m.x 3 < 1 := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using quart
  have pair : m.x 0 * m.x 3 ≤ m.x 1 * m.x 2 := not_lt.mp h2
  have row : SevenLogWeights.w (m.x 1) (m.x 2) ≤ SevenLogWeights.w (m.x 0) (m.x 3) := by
    apply (SevenLogWeights.weight_le_iff (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3)).mpr
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [pair,quart_order]
  have denied := h0
  simp only [v1567,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29631 (m : Model) : 0 < v1571 m → m.v 25 = m.v 67 → False := by
  intro h0 h1
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 2) := (perm403 m).symm.trans (h1.trans (perm412 m))
  have row := input_tri_eq (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) eql
  have denied := h0
  simp only [v1571,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29632 (m : Model) : m.outer 66 → m.v 25 = m.v 67 → ¬ 0 < v1569 m → False := by
  intro h0 h1 h2
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h0
  have row := input_pair_lt (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) pair
  have denied := not_lt.mp h2
  simp only [v1569,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29633 (m : Model) : m.outer 66 → m.v 25 = m.v 67 → ¬ 0 < v1572 m → False := by
  intro h0 h1 h2
  have eql : F (m.x 4) (m.x 0) (m.x 3) = F (m.x 4) (m.x 1) (m.x 2) := (perm403 m).symm.trans (h1.trans (perm412 m))
  have pair : m.x 1 * m.x 2 < m.x 0 * m.x 3 := h0
  have ords := (m.ord (by decide : (4:Fin 7) < 5))
  have tri : F (m.x 5) (m.x 1) (m.x 2) < F (m.x 5) (m.x 0) (m.x 3) := by
    apply ((other_anchor_iff (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) eql).1).mpr
    apply mul_pos <;> linarith only [ords,pair]
  have row := input_tri_lt (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) tri
  have denied := not_lt.mp h2
  simp only [v1572,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
