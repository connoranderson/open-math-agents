import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c406 (m : Model) : ¬ m.hi 238 → m.v 46 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm563 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 5 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c408 (m : Model) : ¬ m.hi 238 → m.v 30 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm360 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 3 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c410 (m : Model) : ¬ m.hi 238 → m.v 29 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm350 m, perm356 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 3 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c411 (m : Model) : m.hi 238 → m.v 46 ≤ m.v 30 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm065 m, perm063 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c412 (m : Model) : ¬ m.hi 238 → m.v 30 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm063 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 0 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c413 (m : Model) : m.hi 238 → m.v 46 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm056 m, perm053 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c414 (m : Model) : ¬ m.hi 238 → m.v 29 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm053 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 0 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c415 (m : Model) : m.hi 238 → m.v 30 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm036 m, perm035 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c416 (m : Model) : ¬ m.hi 238 → m.v 29 ≤ m.v 30 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm035 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 0 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c417 (m : Model) : m.hi 239 → ¬ m.hi 751 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c418 (m : Model) : m.hi 239 → ¬ m.hi 303 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c419 (m : Model) : m.hi 239 → ¬ m.hi 247 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c420 (m : Model) : m.hi 239 → m.v 239 ≤ m.v 47 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm573 m, perm570 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c421 (m : Model) : ¬ m.hi 239 → m.v 47 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm570 m, perm573 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 5 7 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c422 (m : Model) : m.hi 239 → m.v 239 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm375 m, perm370 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c423 (m : Model) : ¬ m.hi 239 → m.v 31 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm370 m, perm375 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 3 7 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c424 (m : Model) : m.hi 239 → m.v 239 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm357 m, perm350 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c425 (m : Model) : ¬ m.hi 239 → m.v 29 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm350 m, perm357 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 3 5 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c426 (m : Model) : m.hi 239 → m.v 47 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm075 m, perm073 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c427 (m : Model) : ¬ m.hi 239 → m.v 31 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm073 m, perm075 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 0 7 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c428 (m : Model) : m.hi 239 → m.v 47 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm057 m, perm053 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c429 (m : Model) : ¬ m.hi 239 → m.v 29 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm053 m, perm057 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 0 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c430 (m : Model) : m.hi 239 → m.v 31 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm037 m, perm035 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c431 (m : Model) : ¬ m.hi 239 → m.v 29 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm035 m, perm037 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 0 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c432 (m : Model) : m.hi 247 → ¬ m.hi 759 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c433 (m : Model) : m.hi 247 → ¬ m.hi 311 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c434 (m : Model) : m.hi 247 → m.v 247 ≤ m.v 55 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm673 m, perm670 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c435 (m : Model) : ¬ m.hi 247 → m.v 55 ≤ m.v 247 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm670 m, perm673 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 6 7 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c436 (m : Model) : m.hi 247 → m.v 247 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm376 m, perm370 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c437 (m : Model) : ¬ m.hi 247 → m.v 31 ≤ m.v 247 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm370 m, perm376 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 3 7 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c438 (m : Model) : m.hi 247 → m.v 247 ≤ m.v 30 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm367 m, perm360 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c440 (m : Model) : m.hi 247 → m.v 55 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm076 m, perm073 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c441 (m : Model) : ¬ m.hi 247 → m.v 31 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm073 m, perm076 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 0 7 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c442 (m : Model) : m.hi 247 → m.v 55 ≤ m.v 30 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm067 m, perm063 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c443 (m : Model) : ¬ m.hi 247 → m.v 30 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm063 m, perm067 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 0 6 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c444 (m : Model) : m.hi 247 → m.v 31 ≤ m.v 30 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm037 m, perm036 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c445 (m : Model) : ¬ m.hi 247 → m.v 30 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm036 m, perm037 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 0 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c447 (m : Model) : m.hi 302 → ¬ m.hi 303 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c448 (m : Model) : m.hi 302 → m.v 302 ≤ m.v 46 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c449 (m : Model) : ¬ m.hi 302 → m.v 46 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm564 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 5 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c451 (m : Model) : ¬ m.hi 302 → m.v 38 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm460 m, perm465 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 4 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c452 (m : Model) : m.hi 302 → m.v 302 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm456 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c453 (m : Model) : ¬ m.hi 302 → m.v 37 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm450 m, perm456 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 4 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c454 (m : Model) : m.hi 302 → m.v 46 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm065 m, perm064 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c455 (m : Model) : ¬ m.hi 302 → m.v 38 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm064 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 0 6 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c456 (m : Model) : m.hi 302 → m.v 46 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm056 m, perm054 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c457 (m : Model) : ¬ m.hi 302 → m.v 37 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm054 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 0 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c458 (m : Model) : m.hi 302 → m.v 38 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm046 m, perm045 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c459 (m : Model) : ¬ m.hi 302 → m.v 37 ≤ m.v 38 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm045 m, perm046 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 0 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c460 (m : Model) : m.hi 303 → ¬ m.hi 815 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c461 (m : Model) : m.hi 303 → ¬ m.hi 311 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c462 (m : Model) : m.hi 303 → m.v 303 ≤ m.v 47 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm574 m, perm570 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c463 (m : Model) : ¬ m.hi 303 → m.v 47 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm570 m, perm574 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 5 7 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c464 (m : Model) : m.hi 303 → m.v 303 ≤ m.v 39 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm475 m, perm470 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c465 (m : Model) : ¬ m.hi 303 → m.v 39 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm470 m, perm475 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 4 7 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c466 (m : Model) : m.hi 303 → m.v 303 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm457 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c467 (m : Model) : ¬ m.hi 303 → m.v 37 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm450 m, perm457 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 4 5 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c468 (m : Model) : m.hi 303 → m.v 47 ≤ m.v 39 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm075 m, perm074 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c469 (m : Model) : ¬ m.hi 303 → m.v 39 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm074 m, perm075 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 0 7 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c470 (m : Model) : m.hi 303 → m.v 47 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm057 m, perm054 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c471 (m : Model) : ¬ m.hi 303 → m.v 37 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm054 m, perm057 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 0 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c472 (m : Model) : m.hi 303 → m.v 39 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm047 m, perm045 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c473 (m : Model) : ¬ m.hi 303 → m.v 37 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm045 m, perm047 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 0 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c475 (m : Model) : m.hi 311 → ¬ m.hi 375 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c476 (m : Model) : m.hi 311 → m.v 311 ≤ m.v 55 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm674 m, perm670 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c477 (m : Model) : ¬ m.hi 311 → m.v 55 ≤ m.v 311 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm670 m, perm674 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 6 7 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c480 (m : Model) : m.hi 311 → m.v 311 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm467 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c482 (m : Model) : m.hi 311 → m.v 55 ≤ m.v 39 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm076 m, perm074 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c483 (m : Model) : ¬ m.hi 311 → m.v 39 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm074 m, perm076 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 0 7 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c484 (m : Model) : m.hi 311 → m.v 55 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm067 m, perm064 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
