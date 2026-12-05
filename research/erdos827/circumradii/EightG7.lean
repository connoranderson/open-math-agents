import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c638 (m : Model) : ¬ m.hi 695 → m.v 86 ≤ m.v 87 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm126 m, perm127 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 1 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c639 (m : Model) : m.hi 741 → ¬ m.hi 1253 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c640 (m : Model) : m.hi 741 → ¬ m.hi 742 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c641 (m : Model) : m.hi 741 → m.v 229 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm453 m, perm451 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c642 (m : Model) : ¬ m.hi 741 → m.v 101 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm451 m, perm453 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 4 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c643 (m : Model) : m.hi 741 → m.v 229 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm354 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c644 (m : Model) : ¬ m.hi 741 → m.v 93 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm351 m, perm354 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 3 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c645 (m : Model) : m.hi 741 → m.v 229 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm345 m, perm341 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c647 (m : Model) : m.hi 741 → m.v 101 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm154 m, perm153 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c648 (m : Model) : ¬ m.hi 741 → m.v 93 ≤ m.v 101 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm153 m, perm154 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 1 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c649 (m : Model) : m.hi 741 → m.v 101 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm145 m, perm143 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c650 (m : Model) : ¬ m.hi 741 → m.v 92 ≤ m.v 101 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm143 m, perm145 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 1 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c651 (m : Model) : m.hi 741 → m.v 93 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm135 m, perm134 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c652 (m : Model) : ¬ m.hi 741 → m.v 92 ≤ m.v 93 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm134 m, perm135 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 1 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c653 (m : Model) : m.hi 742 → ¬ m.hi 1254 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c654 (m : Model) : m.hi 742 → ¬ m.hi 750 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c655 (m : Model) : m.hi 742 → ¬ m.hi 743 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c656 (m : Model) : m.hi 742 → m.v 230 ≤ m.v 102 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm463 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c657 (m : Model) : ¬ m.hi 742 → m.v 102 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm461 m, perm463 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 4 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c658 (m : Model) : m.hi 742 → m.v 230 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm364 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c659 (m : Model) : ¬ m.hi 742 → m.v 94 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm361 m, perm364 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 3 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c661 (m : Model) : ¬ m.hi 742 → m.v 92 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm341 m, perm346 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 3 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c662 (m : Model) : m.hi 742 → m.v 102 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm164 m, perm163 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c663 (m : Model) : ¬ m.hi 742 → m.v 94 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm163 m, perm164 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 1 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c664 (m : Model) : m.hi 742 → m.v 102 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm146 m, perm143 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c665 (m : Model) : ¬ m.hi 742 → m.v 92 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm143 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 1 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c666 (m : Model) : m.hi 742 → m.v 94 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm136 m, perm134 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c667 (m : Model) : ¬ m.hi 742 → m.v 92 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm134 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 1 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c668 (m : Model) : m.hi 743 → ¬ m.hi 1255 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c669 (m : Model) : m.hi 743 → ¬ m.hi 751 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c670 (m : Model) : m.hi 743 → m.v 231 ≤ m.v 103 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm473 m, perm471 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c671 (m : Model) : ¬ m.hi 743 → m.v 103 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm471 m, perm473 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 4 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c672 (m : Model) : m.hi 743 → m.v 231 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm374 m, perm371 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c673 (m : Model) : ¬ m.hi 743 → m.v 95 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm371 m, perm374 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 3 7 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c674 (m : Model) : m.hi 743 → m.v 231 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm347 m, perm341 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c675 (m : Model) : ¬ m.hi 743 → m.v 92 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm341 m, perm347 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 3 4 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c676 (m : Model) : m.hi 743 → m.v 103 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm174 m, perm173 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c677 (m : Model) : ¬ m.hi 743 → m.v 95 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm173 m, perm174 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 1 7 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c678 (m : Model) : m.hi 743 → m.v 103 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm147 m, perm143 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c679 (m : Model) : ¬ m.hi 743 → m.v 92 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm143 m, perm147 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 1 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c680 (m : Model) : m.hi 743 → m.v 95 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm137 m, perm134 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c681 (m : Model) : ¬ m.hi 743 → m.v 92 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm134 m, perm137 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 1 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c682 (m : Model) : m.hi 750 → ¬ m.hi 1262 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c683 (m : Model) : m.hi 750 → ¬ m.hi 814 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c684 (m : Model) : m.hi 750 → ¬ m.hi 751 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c685 (m : Model) : m.hi 750 → m.v 238 ≤ m.v 110 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm561 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c686 (m : Model) : ¬ m.hi 750 → m.v 110 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm563 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 5 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c687 (m : Model) : m.hi 750 → m.v 238 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c688 (m : Model) : ¬ m.hi 750 → m.v 94 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm361 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 3 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c689 (m : Model) : m.hi 750 → m.v 238 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm356 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c691 (m : Model) : m.hi 750 → m.v 110 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm163 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c692 (m : Model) : ¬ m.hi 750 → m.v 94 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm163 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 1 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c693 (m : Model) : m.hi 750 → m.v 110 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm153 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c694 (m : Model) : ¬ m.hi 750 → m.v 93 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm153 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 1 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c695 (m : Model) : m.hi 750 → m.v 94 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm136 m, perm135 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c696 (m : Model) : ¬ m.hi 750 → m.v 93 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm135 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 1 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c697 (m : Model) : m.hi 751 → ¬ m.hi 1263 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c698 (m : Model) : m.hi 751 → ¬ m.hi 815 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c699 (m : Model) : m.hi 751 → ¬ m.hi 759 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c700 (m : Model) : m.hi 751 → m.v 239 ≤ m.v 111 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm573 m, perm571 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c701 (m : Model) : ¬ m.hi 751 → m.v 111 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm571 m, perm573 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 5 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c702 (m : Model) : m.hi 751 → m.v 239 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm375 m, perm371 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c703 (m : Model) : ¬ m.hi 751 → m.v 95 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm371 m, perm375 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 3 7 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c704 (m : Model) : m.hi 751 → m.v 239 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm357 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c705 (m : Model) : ¬ m.hi 751 → m.v 93 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm351 m, perm357 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 3 5 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c706 (m : Model) : m.hi 751 → m.v 111 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm175 m, perm173 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c707 (m : Model) : ¬ m.hi 751 → m.v 95 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm173 m, perm175 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 1 7 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c708 (m : Model) : m.hi 751 → m.v 111 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm157 m, perm153 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c709 (m : Model) : ¬ m.hi 751 → m.v 93 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm153 m, perm157 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 1 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c710 (m : Model) : m.hi 751 → m.v 95 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm137 m, perm135 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
