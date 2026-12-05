import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c330 (m : Model) : m.hi 175 → ¬ m.hi 687 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c331 (m : Model) : m.hi 175 → ¬ m.hi 239 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c332 (m : Model) : m.hi 175 → ¬ m.hi 183 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c333 (m : Model) : m.hi 175 → m.v 175 ≤ m.v 47 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm572 m, perm570 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c334 (m : Model) : ¬ m.hi 175 → m.v 47 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm570 m, perm572 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 5 7 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c335 (m : Model) : m.hi 175 → m.v 175 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm275 m, perm270 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c336 (m : Model) : ¬ m.hi 175 → m.v 23 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm270 m, perm275 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 2 7 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c337 (m : Model) : m.hi 175 → m.v 175 ≤ m.v 21 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm257 m, perm250 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c338 (m : Model) : ¬ m.hi 175 → m.v 21 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm250 m, perm257 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 2 5 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c339 (m : Model) : m.hi 175 → m.v 47 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm075 m, perm072 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c340 (m : Model) : ¬ m.hi 175 → m.v 23 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm072 m, perm075 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 0 7 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c341 (m : Model) : m.hi 175 → m.v 47 ≤ m.v 21 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm057 m, perm052 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c342 (m : Model) : ¬ m.hi 175 → m.v 21 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm052 m, perm057 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 0 5 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c343 (m : Model) : m.hi 175 → m.v 23 ≤ m.v 21 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm027 m, perm025 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c344 (m : Model) : ¬ m.hi 175 → m.v 21 ≤ m.v 23 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  rw [perm025 m, perm027 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 0 2 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c345 (m : Model) : m.hi 183 → ¬ m.hi 695 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c346 (m : Model) : m.hi 183 → ¬ m.hi 247 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c347 (m : Model) : m.hi 183 → m.v 183 ≤ m.v 55 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm672 m, perm670 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c348 (m : Model) : ¬ m.hi 183 → m.v 55 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm670 m, perm672 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 6 7 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c349 (m : Model) : m.hi 183 → m.v 183 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm276 m, perm270 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c350 (m : Model) : ¬ m.hi 183 → m.v 23 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm270 m, perm276 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 2 7 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c351 (m : Model) : m.hi 183 → m.v 183 ≤ m.v 22 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm267 m, perm260 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c352 (m : Model) : ¬ m.hi 183 → m.v 22 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm260 m, perm267 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 2 6 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c353 (m : Model) : m.hi 183 → m.v 55 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm076 m, perm072 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c354 (m : Model) : ¬ m.hi 183 → m.v 23 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm072 m, perm076 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 0 7 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c355 (m : Model) : m.hi 183 → m.v 55 ≤ m.v 22 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm067 m, perm062 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c356 (m : Model) : ¬ m.hi 183 → m.v 22 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm062 m, perm067 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 0 6 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c357 (m : Model) : m.hi 183 → m.v 23 ≤ m.v 22 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm027 m, perm026 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c358 (m : Model) : ¬ m.hi 183 → m.v 22 ≤ m.v 23 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  rw [perm026 m, perm027 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 0 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c359 (m : Model) : m.hi 229 → ¬ m.hi 741 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c360 (m : Model) : m.hi 229 → ¬ m.hi 230 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c361 (m : Model) : m.hi 229 → m.v 229 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm453 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c362 (m : Model) : ¬ m.hi 229 → m.v 37 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm450 m, perm453 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 4 5 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c364 (m : Model) : ¬ m.hi 229 → m.v 29 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm350 m, perm354 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 3 5 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c365 (m : Model) : m.hi 229 → m.v 229 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm345 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c366 (m : Model) : ¬ m.hi 229 → m.v 28 ≤ m.v 229 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm340 m, perm345 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c367 (m : Model) : m.hi 229 → m.v 37 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm054 m, perm053 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c368 (m : Model) : ¬ m.hi 229 → m.v 29 ≤ m.v 37 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm053 m, perm054 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 0 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c369 (m : Model) : m.hi 229 → m.v 37 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm045 m, perm043 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c370 (m : Model) : ¬ m.hi 229 → m.v 28 ≤ m.v 37 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm043 m, perm045 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 0 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c371 (m : Model) : m.hi 229 → m.v 29 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm035 m, perm034 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c372 (m : Model) : ¬ m.hi 229 → m.v 28 ≤ m.v 29 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm034 m, perm035 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 0 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c374 (m : Model) : m.hi 230 → ¬ m.hi 238 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c375 (m : Model) : m.hi 230 → ¬ m.hi 231 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c376 (m : Model) : m.hi 230 → m.v 230 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm463 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c377 (m : Model) : ¬ m.hi 230 → m.v 38 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm460 m, perm463 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 4 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c380 (m : Model) : m.hi 230 → m.v 230 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm346 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c382 (m : Model) : m.hi 230 → m.v 38 ≤ m.v 30 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm064 m, perm063 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c383 (m : Model) : ¬ m.hi 230 → m.v 30 ≤ m.v 38 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm063 m, perm064 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 0 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c384 (m : Model) : m.hi 230 → m.v 38 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm046 m, perm043 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c386 (m : Model) : m.hi 230 → m.v 30 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm036 m, perm034 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c387 (m : Model) : ¬ m.hi 230 → m.v 28 ≤ m.v 30 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm034 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 0 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c388 (m : Model) : m.hi 231 → ¬ m.hi 743 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c389 (m : Model) : m.hi 231 → ¬ m.hi 239 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c390 (m : Model) : m.hi 231 → m.v 231 ≤ m.v 39 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm473 m, perm470 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c391 (m : Model) : ¬ m.hi 231 → m.v 39 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm470 m, perm473 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 4 7 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c392 (m : Model) : m.hi 231 → m.v 231 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm374 m, perm370 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c393 (m : Model) : ¬ m.hi 231 → m.v 31 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm370 m, perm374 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 3 7 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c394 (m : Model) : m.hi 231 → m.v 231 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm347 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c395 (m : Model) : ¬ m.hi 231 → m.v 28 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm340 m, perm347 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 3 4 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c396 (m : Model) : m.hi 231 → m.v 39 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm074 m, perm073 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c397 (m : Model) : ¬ m.hi 231 → m.v 31 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm073 m, perm074 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 0 7 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c398 (m : Model) : m.hi 231 → m.v 39 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm047 m, perm043 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c399 (m : Model) : ¬ m.hi 231 → m.v 28 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm043 m, perm047 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 0 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c400 (m : Model) : m.hi 231 → m.v 31 ≤ m.v 28 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm037 m, perm034 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c401 (m : Model) : ¬ m.hi 231 → m.v 28 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm034 m, perm037 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 0 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c402 (m : Model) : m.hi 238 → ¬ m.hi 750 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c403 (m : Model) : m.hi 238 → ¬ m.hi 302 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c404 (m : Model) : m.hi 238 → ¬ m.hi 239 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c405 (m : Model) : m.hi 238 → m.v 238 ≤ m.v 46 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
