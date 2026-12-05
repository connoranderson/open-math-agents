import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c567 (m : Model) : m.hi 677 → m.v 85 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm125 m, perm124 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c568 (m : Model) : ¬ m.hi 677 → m.v 84 ≤ m.v 85 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm124 m, perm125 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 1 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c569 (m : Model) : m.hi 678 → ¬ m.hi 742 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c570 (m : Model) : m.hi 678 → ¬ m.hi 686 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c571 (m : Model) : m.hi 678 → ¬ m.hi 679 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c572 (m : Model) : m.hi 678 → m.v 166 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm462 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c573 (m : Model) : ¬ m.hi 678 → m.v 102 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm461 m, perm462 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 4 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c574 (m : Model) : m.hi 678 → m.v 166 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm264 m, perm261 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c575 (m : Model) : ¬ m.hi 678 → m.v 86 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm261 m, perm264 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 2 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c576 (m : Model) : m.hi 678 → m.v 166 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm246 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c577 (m : Model) : ¬ m.hi 678 → m.v 84 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm241 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 2 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c578 (m : Model) : m.hi 678 → m.v 102 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm164 m, perm162 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c579 (m : Model) : ¬ m.hi 678 → m.v 86 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm162 m, perm164 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 1 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c580 (m : Model) : m.hi 678 → m.v 102 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm146 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c581 (m : Model) : ¬ m.hi 678 → m.v 84 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm142 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 1 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c582 (m : Model) : m.hi 678 → m.v 86 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm126 m, perm124 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c583 (m : Model) : ¬ m.hi 678 → m.v 84 ≤ m.v 86 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm124 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 1 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c584 (m : Model) : m.hi 679 → ¬ m.hi 743 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c585 (m : Model) : m.hi 679 → ¬ m.hi 687 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c586 (m : Model) : m.hi 679 → m.v 167 ≤ m.v 103 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm472 m, perm471 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c587 (m : Model) : ¬ m.hi 679 → m.v 103 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm471 m, perm472 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 4 7 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c588 (m : Model) : m.hi 679 → m.v 167 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm274 m, perm271 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c589 (m : Model) : ¬ m.hi 679 → m.v 87 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm271 m, perm274 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 2 7 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c590 (m : Model) : m.hi 679 → m.v 167 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm247 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c591 (m : Model) : ¬ m.hi 679 → m.v 84 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm241 m, perm247 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 2 4 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c592 (m : Model) : m.hi 679 → m.v 103 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm174 m, perm172 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c593 (m : Model) : ¬ m.hi 679 → m.v 87 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm172 m, perm174 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 1 7 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c594 (m : Model) : m.hi 679 → m.v 103 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm147 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c595 (m : Model) : ¬ m.hi 679 → m.v 84 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm142 m, perm147 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 1 4 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c596 (m : Model) : m.hi 679 → m.v 87 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm127 m, perm124 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c597 (m : Model) : ¬ m.hi 679 → m.v 84 ≤ m.v 87 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm124 m, perm127 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 1 2 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c598 (m : Model) : m.hi 686 → ¬ m.hi 750 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c599 (m : Model) : m.hi 686 → ¬ m.hi 687 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c600 (m : Model) : m.hi 686 → m.v 174 ≤ m.v 110 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm561 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c601 (m : Model) : ¬ m.hi 686 → m.v 110 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm562 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 5 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c602 (m : Model) : m.hi 686 → m.v 174 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm261 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c603 (m : Model) : ¬ m.hi 686 → m.v 86 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm261 m, perm265 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 2 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c604 (m : Model) : m.hi 686 → m.v 174 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c605 (m : Model) : ¬ m.hi 686 → m.v 85 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm251 m, perm256 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c606 (m : Model) : m.hi 686 → m.v 110 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm162 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c607 (m : Model) : ¬ m.hi 686 → m.v 86 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm162 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 1 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c608 (m : Model) : m.hi 686 → m.v 110 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c609 (m : Model) : ¬ m.hi 686 → m.v 85 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm152 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 1 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c610 (m : Model) : m.hi 686 → m.v 86 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm126 m, perm125 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c611 (m : Model) : ¬ m.hi 686 → m.v 85 ≤ m.v 86 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm125 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 1 2 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c612 (m : Model) : m.hi 687 → ¬ m.hi 751 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c613 (m : Model) : m.hi 687 → ¬ m.hi 695 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c614 (m : Model) : m.hi 687 → m.v 175 ≤ m.v 111 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm572 m, perm571 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c615 (m : Model) : ¬ m.hi 687 → m.v 111 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm571 m, perm572 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 5 7 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c616 (m : Model) : m.hi 687 → m.v 175 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm275 m, perm271 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c617 (m : Model) : ¬ m.hi 687 → m.v 87 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm271 m, perm275 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 2 7 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c618 (m : Model) : m.hi 687 → m.v 175 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm257 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c619 (m : Model) : ¬ m.hi 687 → m.v 85 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm251 m, perm257 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 2 5 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c620 (m : Model) : m.hi 687 → m.v 111 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm175 m, perm172 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c621 (m : Model) : ¬ m.hi 687 → m.v 87 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm172 m, perm175 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 1 7 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c622 (m : Model) : m.hi 687 → m.v 111 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm157 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c623 (m : Model) : ¬ m.hi 687 → m.v 85 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm152 m, perm157 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 1 5 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c624 (m : Model) : m.hi 687 → m.v 87 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm127 m, perm125 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c625 (m : Model) : ¬ m.hi 687 → m.v 85 ≤ m.v 87 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm125 m, perm127 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 1 2 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c626 (m : Model) : m.hi 695 → ¬ m.hi 759 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c627 (m : Model) : m.hi 695 → m.v 183 ≤ m.v 119 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm672 m, perm671 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c628 (m : Model) : ¬ m.hi 695 → m.v 119 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm671 m, perm672 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 6 7 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c629 (m : Model) : m.hi 695 → m.v 183 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm276 m, perm271 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c630 (m : Model) : ¬ m.hi 695 → m.v 87 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm271 m, perm276 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 2 7 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c631 (m : Model) : m.hi 695 → m.v 183 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm267 m, perm261 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c633 (m : Model) : m.hi 695 → m.v 119 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm176 m, perm172 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c634 (m : Model) : ¬ m.hi 695 → m.v 87 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm172 m, perm176 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 1 7 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c635 (m : Model) : m.hi 695 → m.v 119 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm167 m, perm162 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c636 (m : Model) : ¬ m.hi 695 → m.v 86 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm162 m, perm167 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 1 6 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c637 (m : Model) : m.hi 695 → m.v 87 ≤ m.v 86 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm127 m, perm126 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
