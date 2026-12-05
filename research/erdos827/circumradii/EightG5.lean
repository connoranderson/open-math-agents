import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c486 (m : Model) : m.hi 311 → m.v 39 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm047 m, perm046 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c487 (m : Model) : ¬ m.hi 311 → m.v 38 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm046 m, perm047 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 0 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c490 (m : Model) : ¬ m.hi 375 → m.v 55 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm670 m, perm675 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 6 7 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c492 (m : Model) : ¬ m.hi 375 → m.v 47 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm570 m, perm576 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 5 7 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c494 (m : Model) : ¬ m.hi 375 → m.v 46 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm560 m, perm567 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 5 6 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c495 (m : Model) : m.hi 375 → m.v 55 ≤ m.v 47 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm076 m, perm075 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c496 (m : Model) : ¬ m.hi 375 → m.v 47 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm075 m, perm076 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 0 7 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c497 (m : Model) : m.hi 375 → m.v 55 ≤ m.v 46 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm067 m, perm065 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c498 (m : Model) : ¬ m.hi 375 → m.v 46 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm065 m, perm067 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 0 6 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c499 (m : Model) : m.hi 375 → m.v 47 ≤ m.v 46 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm057 m, perm056 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c501 (m : Model) : m.hi 668 → ¬ m.hi 669 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5))

theorem c502 (m : Model) : m.hi 668 → m.v 156 ≤ m.v 92 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm342 m, perm341 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c503 (m : Model) : ¬ m.hi 668 → m.v 92 ≤ m.v 156 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm341 m, perm342 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 3 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c504 (m : Model) : m.hi 668 → m.v 156 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm243 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c505 (m : Model) : ¬ m.hi 668 → m.v 84 ≤ m.v 156 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm241 m, perm243 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 2 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c506 (m : Model) : m.hi 668 → m.v 156 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm234 m, perm231 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c507 (m : Model) : ¬ m.hi 668 → m.v 83 ≤ m.v 156 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm231 m, perm234 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 2 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c508 (m : Model) : m.hi 668 → m.v 92 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm143 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c509 (m : Model) : ¬ m.hi 668 → m.v 84 ≤ m.v 92 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm142 m, perm143 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 1 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c511 (m : Model) : ¬ m.hi 668 → m.v 83 ≤ m.v 92 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm132 m, perm134 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c512 (m : Model) : m.hi 668 → m.v 84 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm124 m, perm123 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c513 (m : Model) : ¬ m.hi 668 → m.v 83 ≤ m.v 84 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm123 m, perm124 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c514 (m : Model) : m.hi 669 → ¬ m.hi 677 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c515 (m : Model) : m.hi 669 → ¬ m.hi 670 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6))

theorem c516 (m : Model) : m.hi 669 → m.v 157 ≤ m.v 93 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm352 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c517 (m : Model) : ¬ m.hi 669 → m.v 93 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm351 m, perm352 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 3 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c518 (m : Model) : m.hi 669 → m.v 157 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm253 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c519 (m : Model) : ¬ m.hi 669 → m.v 85 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm251 m, perm253 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 2 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c520 (m : Model) : m.hi 669 → m.v 157 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm235 m, perm231 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c521 (m : Model) : ¬ m.hi 669 → m.v 83 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm231 m, perm235 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 2 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c522 (m : Model) : m.hi 669 → m.v 93 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm153 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c523 (m : Model) : ¬ m.hi 669 → m.v 85 ≤ m.v 93 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm152 m, perm153 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 1 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c524 (m : Model) : m.hi 669 → m.v 93 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm135 m, perm132 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c525 (m : Model) : ¬ m.hi 669 → m.v 83 ≤ m.v 93 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm132 m, perm135 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 1 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c527 (m : Model) : ¬ m.hi 669 → m.v 83 ≤ m.v 85 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm123 m, perm125 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 1 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c528 (m : Model) : m.hi 670 → ¬ m.hi 678 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c529 (m : Model) : m.hi 670 → ¬ m.hi 671 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 7))

theorem c530 (m : Model) : m.hi 670 → m.v 158 ≤ m.v 94 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm362 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c531 (m : Model) : ¬ m.hi 670 → m.v 94 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm361 m, perm362 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 3 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c533 (m : Model) : ¬ m.hi 670 → m.v 86 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm261 m, perm263 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 2 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c535 (m : Model) : ¬ m.hi 670 → m.v 83 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm231 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 2 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c537 (m : Model) : ¬ m.hi 670 → m.v 86 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm162 m, perm163 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 1 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c539 (m : Model) : ¬ m.hi 670 → m.v 83 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm132 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 1 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c540 (m : Model) : m.hi 670 → m.v 86 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm126 m, perm123 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c541 (m : Model) : ¬ m.hi 670 → m.v 83 ≤ m.v 86 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm123 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 1 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c542 (m : Model) : m.hi 671 → ¬ m.hi 679 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c543 (m : Model) : m.hi 671 → m.v 159 ≤ m.v 95 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm372 m, perm371 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c544 (m : Model) : ¬ m.hi 671 → m.v 95 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm371 m, perm372 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 3 7 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c545 (m : Model) : m.hi 671 → m.v 159 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm273 m, perm271 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c546 (m : Model) : ¬ m.hi 671 → m.v 87 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm271 m, perm273 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 2 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c547 (m : Model) : m.hi 671 → m.v 159 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm237 m, perm231 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c548 (m : Model) : ¬ m.hi 671 → m.v 83 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm231 m, perm237 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 2 3 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c549 (m : Model) : m.hi 671 → m.v 95 ≤ m.v 87 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm173 m, perm172 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c550 (m : Model) : ¬ m.hi 671 → m.v 87 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm172 m, perm173 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 1 7 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c551 (m : Model) : m.hi 671 → m.v 95 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm137 m, perm132 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c552 (m : Model) : ¬ m.hi 671 → m.v 83 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm132 m, perm137 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 1 3 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c553 (m : Model) : m.hi 671 → m.v 87 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm127 m, perm123 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c554 (m : Model) : ¬ m.hi 671 → m.v 83 ≤ m.v 87 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm123 m, perm127 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 1 2 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c555 (m : Model) : m.hi 677 → ¬ m.hi 741 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c556 (m : Model) : m.hi 677 → ¬ m.hi 678 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c557 (m : Model) : m.hi 677 → m.v 165 ≤ m.v 101 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm452 m, perm451 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c558 (m : Model) : ¬ m.hi 677 → m.v 101 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm451 m, perm452 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 4 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c559 (m : Model) : m.hi 677 → m.v 165 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm254 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c560 (m : Model) : ¬ m.hi 677 → m.v 85 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm251 m, perm254 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 2 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c561 (m : Model) : m.hi 677 → m.v 165 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm245 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c562 (m : Model) : ¬ m.hi 677 → m.v 84 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm241 m, perm245 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 2 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c563 (m : Model) : m.hi 677 → m.v 101 ≤ m.v 85 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm154 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c564 (m : Model) : ¬ m.hi 677 → m.v 85 ≤ m.v 101 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm152 m, perm154 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 1 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c565 (m : Model) : m.hi 677 → m.v 101 ≤ m.v 84 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm145 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c566 (m : Model) : ¬ m.hi 677 → m.v 84 ≤ m.v 101 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm142 m, perm145 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 1 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
