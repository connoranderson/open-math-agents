import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c711 (m : Model) : ¬ m.hi 751 → m.v 93 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm135 m, perm137 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 1 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c712 (m : Model) : m.hi 759 → ¬ m.hi 1271 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c713 (m : Model) : m.hi 759 → ¬ m.hi 823 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c714 (m : Model) : m.hi 759 → m.v 247 ≤ m.v 119 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm673 m, perm671 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c715 (m : Model) : ¬ m.hi 759 → m.v 119 ≤ m.v 247 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm671 m, perm673 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 6 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c716 (m : Model) : m.hi 759 → m.v 247 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm376 m, perm371 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c717 (m : Model) : ¬ m.hi 759 → m.v 95 ≤ m.v 247 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm371 m, perm376 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 3 7 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c718 (m : Model) : m.hi 759 → m.v 247 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm367 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c720 (m : Model) : m.hi 759 → m.v 119 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm176 m, perm173 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c721 (m : Model) : ¬ m.hi 759 → m.v 95 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm173 m, perm176 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 1 7 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c722 (m : Model) : m.hi 759 → m.v 119 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm167 m, perm163 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c724 (m : Model) : m.hi 759 → m.v 95 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm137 m, perm136 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c725 (m : Model) : ¬ m.hi 759 → m.v 94 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm136 m, perm137 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 1 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c726 (m : Model) : m.hi 814 → ¬ m.hi 1326 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c727 (m : Model) : m.hi 814 → ¬ m.hi 815 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c728 (m : Model) : m.hi 814 → m.v 302 ≤ m.v 110 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm561 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c729 (m : Model) : ¬ m.hi 814 → m.v 110 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm564 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 5 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c730 (m : Model) : m.hi 814 → m.v 302 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c731 (m : Model) : ¬ m.hi 814 → m.v 102 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm461 m, perm465 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 4 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c732 (m : Model) : m.hi 814 → m.v 302 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm456 m, perm451 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c734 (m : Model) : m.hi 814 → m.v 110 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm164 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c735 (m : Model) : ¬ m.hi 814 → m.v 102 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm164 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 1 6 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c736 (m : Model) : m.hi 814 → m.v 110 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm154 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c737 (m : Model) : ¬ m.hi 814 → m.v 101 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm154 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 1 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c738 (m : Model) : m.hi 814 → m.v 102 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm146 m, perm145 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c739 (m : Model) : ¬ m.hi 814 → m.v 101 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm145 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 1 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c740 (m : Model) : m.hi 815 → ¬ m.hi 1327 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c741 (m : Model) : m.hi 815 → ¬ m.hi 823 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c742 (m : Model) : m.hi 815 → m.v 303 ≤ m.v 111 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm574 m, perm571 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c743 (m : Model) : ¬ m.hi 815 → m.v 111 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm571 m, perm574 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 5 7 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c744 (m : Model) : m.hi 815 → m.v 303 ≤ m.v 103 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm475 m, perm471 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c745 (m : Model) : ¬ m.hi 815 → m.v 103 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm471 m, perm475 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 4 7 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c746 (m : Model) : m.hi 815 → m.v 303 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm457 m, perm451 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c747 (m : Model) : ¬ m.hi 815 → m.v 101 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm451 m, perm457 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 4 5 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c748 (m : Model) : m.hi 815 → m.v 111 ≤ m.v 103 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm175 m, perm174 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c749 (m : Model) : ¬ m.hi 815 → m.v 103 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm174 m, perm175 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 1 7 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c750 (m : Model) : m.hi 815 → m.v 111 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm157 m, perm154 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c751 (m : Model) : ¬ m.hi 815 → m.v 101 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm154 m, perm157 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 1 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c752 (m : Model) : m.hi 815 → m.v 103 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm147 m, perm145 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c755 (m : Model) : m.hi 823 → ¬ m.hi 887 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c756 (m : Model) : m.hi 823 → m.v 311 ≤ m.v 119 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm674 m, perm671 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c757 (m : Model) : ¬ m.hi 823 → m.v 119 ≤ m.v 311 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm671 m, perm674 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 6 7 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c758 (m : Model) : m.hi 823 → m.v 311 ≤ m.v 103 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm476 m, perm471 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c759 (m : Model) : ¬ m.hi 823 → m.v 103 ≤ m.v 311 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm471 m, perm476 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 4 7 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c760 (m : Model) : m.hi 823 → m.v 311 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm467 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c762 (m : Model) : m.hi 823 → m.v 119 ≤ m.v 103 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm176 m, perm174 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c764 (m : Model) : m.hi 823 → m.v 119 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm167 m, perm164 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c766 (m : Model) : m.hi 823 → m.v 103 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm147 m, perm146 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c767 (m : Model) : ¬ m.hi 823 → m.v 102 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm146 m, perm147 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 1 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c768 (m : Model) : m.hi 887 → ¬ m.hi 1399 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c769 (m : Model) : m.hi 887 → m.v 375 ≤ m.v 119 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm675 m, perm671 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c770 (m : Model) : ¬ m.hi 887 → m.v 119 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm671 m, perm675 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 6 7 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c771 (m : Model) : m.hi 887 → m.v 375 ≤ m.v 111 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm576 m, perm571 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c772 (m : Model) : ¬ m.hi 887 → m.v 111 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm571 m, perm576 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 5 7 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c774 (m : Model) : ¬ m.hi 887 → m.v 110 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm561 m, perm567 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 5 6 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c775 (m : Model) : m.hi 887 → m.v 119 ≤ m.v 111 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm176 m, perm175 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c776 (m : Model) : ¬ m.hi 887 → m.v 111 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm175 m, perm176 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 1 7 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c777 (m : Model) : m.hi 887 → m.v 119 ≤ m.v 110 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm167 m, perm165 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c779 (m : Model) : m.hi 887 → m.v 111 ≤ m.v 110 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm157 m, perm156 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c780 (m : Model) : ¬ m.hi 887 → m.v 110 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm156 m, perm157 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 1 5 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c781 (m : Model) : m.hi 1253 → ¬ m.hi 1254 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c782 (m : Model) : m.hi 1253 → m.v 229 ≤ m.v 165 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm453 m, perm452 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c783 (m : Model) : ¬ m.hi 1253 → m.v 165 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm452 m, perm453 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 4 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c784 (m : Model) : m.hi 1253 → m.v 229 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm354 m, perm352 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c785 (m : Model) : ¬ m.hi 1253 → m.v 157 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm352 m, perm354 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 3 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c786 (m : Model) : m.hi 1253 → m.v 229 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm345 m, perm342 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c788 (m : Model) : m.hi 1253 → m.v 165 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm254 m, perm253 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c789 (m : Model) : ¬ m.hi 1253 → m.v 157 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm253 m, perm254 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 2 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c790 (m : Model) : m.hi 1253 → m.v 165 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm245 m, perm243 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c791 (m : Model) : ¬ m.hi 1253 → m.v 156 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm243 m, perm245 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 2 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
