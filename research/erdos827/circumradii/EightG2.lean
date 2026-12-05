import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c224 (m : Model) : ¬ m.hi 156 → m.v 19 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm023 m, perm024 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 0 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c226 (m : Model) : m.hi 157 → ¬ m.hi 165 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c227 (m : Model) : m.hi 157 → ¬ m.hi 158 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6))

theorem c229 (m : Model) : ¬ m.hi 157 → m.v 29 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm350 m, perm352 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 3 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c231 (m : Model) : ¬ m.hi 157 → m.v 21 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm250 m, perm253 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 2 5 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c233 (m : Model) : ¬ m.hi 157 → m.v 19 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm230 m, perm235 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 2 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c234 (m : Model) : m.hi 157 → m.v 29 ≤ m.v 21 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm053 m, perm052 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c235 (m : Model) : ¬ m.hi 157 → m.v 21 ≤ m.v 29 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm052 m, perm053 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 0 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c237 (m : Model) : ¬ m.hi 157 → m.v 19 ≤ m.v 29 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm032 m, perm035 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 0 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c238 (m : Model) : m.hi 157 → m.v 21 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm025 m, perm023 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c239 (m : Model) : ¬ m.hi 157 → m.v 19 ≤ m.v 21 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm023 m, perm025 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 0 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c241 (m : Model) : m.hi 158 → ¬ m.hi 166 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c242 (m : Model) : m.hi 158 → ¬ m.hi 159 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 7))

theorem c244 (m : Model) : ¬ m.hi 158 → m.v 30 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm360 m, perm362 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 3 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c246 (m : Model) : ¬ m.hi 158 → m.v 22 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm260 m, perm263 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 2 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c248 (m : Model) : ¬ m.hi 158 → m.v 19 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm230 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 2 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c250 (m : Model) : ¬ m.hi 158 → m.v 22 ≤ m.v 30 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm062 m, perm063 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 0 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c252 (m : Model) : ¬ m.hi 158 → m.v 19 ≤ m.v 30 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm032 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 0 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c254 (m : Model) : ¬ m.hi 158 → m.v 19 ≤ m.v 22 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm023 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 0 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c255 (m : Model) : m.hi 159 → ¬ m.hi 671 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (7 : Fin 8) ≤ 7))

theorem c256 (m : Model) : m.hi 159 → ¬ m.hi 167 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c258 (m : Model) : ¬ m.hi 159 → m.v 31 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm370 m, perm372 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 3 7 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c260 (m : Model) : ¬ m.hi 159 → m.v 23 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm270 m, perm273 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 2 7 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c262 (m : Model) : ¬ m.hi 159 → m.v 19 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm230 m, perm237 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 2 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c263 (m : Model) : m.hi 159 → m.v 31 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm073 m, perm072 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c264 (m : Model) : ¬ m.hi 159 → m.v 23 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm072 m, perm073 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 0 7 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c266 (m : Model) : ¬ m.hi 159 → m.v 19 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm032 m, perm037 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 0 3 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c267 (m : Model) : m.hi 159 → m.v 23 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm027 m, perm023 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c268 (m : Model) : ¬ m.hi 159 → m.v 19 ≤ m.v 23 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  rw [perm023 m, perm027 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 0 2 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c269 (m : Model) : m.hi 165 → ¬ m.hi 677 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c270 (m : Model) : m.hi 165 → ¬ m.hi 229 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c271 (m : Model) : m.hi 165 → ¬ m.hi 166 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c272 (m : Model) : m.hi 165 → m.v 165 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm452 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c273 (m : Model) : ¬ m.hi 165 → m.v 37 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm450 m, perm452 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 4 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c275 (m : Model) : ¬ m.hi 165 → m.v 21 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm250 m, perm254 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 2 5 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c277 (m : Model) : ¬ m.hi 165 → m.v 20 ≤ m.v 165 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm240 m, perm245 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 2 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c278 (m : Model) : m.hi 165 → m.v 37 ≤ m.v 21 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm054 m, perm052 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c279 (m : Model) : ¬ m.hi 165 → m.v 21 ≤ m.v 37 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm052 m, perm054 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 0 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c280 (m : Model) : m.hi 165 → m.v 37 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm045 m, perm042 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c281 (m : Model) : ¬ m.hi 165 → m.v 20 ≤ m.v 37 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm042 m, perm045 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 0 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c282 (m : Model) : m.hi 165 → m.v 21 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm025 m, perm024 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c283 (m : Model) : ¬ m.hi 165 → m.v 20 ≤ m.v 21 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm024 m, perm025 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 0 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c285 (m : Model) : m.hi 166 → ¬ m.hi 230 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c286 (m : Model) : m.hi 166 → ¬ m.hi 174 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c287 (m : Model) : m.hi 166 → ¬ m.hi 167 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c288 (m : Model) : m.hi 166 → m.v 166 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm462 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c289 (m : Model) : ¬ m.hi 166 → m.v 38 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm460 m, perm462 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 4 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c290 (m : Model) : m.hi 166 → m.v 166 ≤ m.v 22 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm264 m, perm260 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c292 (m : Model) : m.hi 166 → m.v 166 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm246 m, perm240 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c295 (m : Model) : ¬ m.hi 166 → m.v 22 ≤ m.v 38 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm062 m, perm064 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 0 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c299 (m : Model) : ¬ m.hi 166 → m.v 20 ≤ m.v 22 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm024 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 0 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c300 (m : Model) : m.hi 167 → ¬ m.hi 679 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c301 (m : Model) : m.hi 167 → ¬ m.hi 231 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c302 (m : Model) : m.hi 167 → ¬ m.hi 175 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c303 (m : Model) : m.hi 167 → m.v 167 ≤ m.v 39 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm472 m, perm470 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c304 (m : Model) : ¬ m.hi 167 → m.v 39 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm470 m, perm472 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 4 7 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c306 (m : Model) : ¬ m.hi 167 → m.v 23 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm270 m, perm274 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 2 7 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c308 (m : Model) : ¬ m.hi 167 → m.v 20 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm240 m, perm247 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 2 4 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c309 (m : Model) : m.hi 167 → m.v 39 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm074 m, perm072 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c310 (m : Model) : ¬ m.hi 167 → m.v 23 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm072 m, perm074 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 0 7 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c312 (m : Model) : ¬ m.hi 167 → m.v 20 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm042 m, perm047 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 0 4 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c313 (m : Model) : m.hi 167 → m.v 23 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm027 m, perm024 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c314 (m : Model) : ¬ m.hi 167 → m.v 20 ≤ m.v 23 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  rw [perm024 m, perm027 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 0 2 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c316 (m : Model) : m.hi 174 → ¬ m.hi 238 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c317 (m : Model) : m.hi 174 → ¬ m.hi 175 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c318 (m : Model) : m.hi 174 → m.v 174 ≤ m.v 46 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c319 (m : Model) : ¬ m.hi 174 → m.v 46 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm562 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 5 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c325 (m : Model) : ¬ m.hi 174 → m.v 22 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm062 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 0 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c327 (m : Model) : ¬ m.hi 174 → m.v 21 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm052 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 0 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c329 (m : Model) : ¬ m.hi 174 → m.v 21 ≤ m.v 22 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm025 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 0 2 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
