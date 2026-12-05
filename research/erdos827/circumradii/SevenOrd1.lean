import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c252 (m : Model) : m.hi 181 → m.v 27 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm036 m, perm034 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c253 (m : Model) : ¬ m.hi 181 → m.v 25 ≤ m.v 27 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm034 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 0 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c254 (m : Model) : m.hi 188 → ¬ m.hi 531 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c255 (m : Model) : m.hi 188 → ¬ m.hi 237 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (3 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c256 (m : Model) : m.hi 188 → m.v 188 ≤ m.v 41 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c257 (m : Model) : ¬ m.hi 188 → m.v 41 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm563 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 5 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c258 (m : Model) : m.hi 188 → m.v 188 ≤ m.v 27 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm360 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c259 (m : Model) : ¬ m.hi 188 → m.v 27 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm360 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 3 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c260 (m : Model) : m.hi 188 → m.v 188 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm356 m, perm350 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c261 (m : Model) : ¬ m.hi 188 → m.v 26 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm350 m, perm356 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 3 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c262 (m : Model) : m.hi 188 → m.v 41 ≤ m.v 27 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm065 m, perm063 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c263 (m : Model) : ¬ m.hi 188 → m.v 27 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm063 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 0 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c264 (m : Model) : m.hi 188 → m.v 41 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm056 m, perm053 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c265 (m : Model) : ¬ m.hi 188 → m.v 26 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm053 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 0 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c266 (m : Model) : m.hi 188 → m.v 27 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm036 m, perm035 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c267 (m : Model) : ¬ m.hi 188 → m.v 26 ≤ m.v 27 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm035 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 0 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c268 (m : Model) : m.hi 237 → ¬ m.hi 580 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c269 (m : Model) : m.hi 237 → m.v 237 ≤ m.v 41 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c270 (m : Model) : ¬ m.hi 237 → m.v 41 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm564 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 5 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c271 (m : Model) : m.hi 237 → m.v 237 ≤ m.v 34 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c272 (m : Model) : ¬ m.hi 237 → m.v 34 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm460 m, perm465 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 4 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c273 (m : Model) : m.hi 237 → m.v 237 ≤ m.v 33 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm456 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c274 (m : Model) : ¬ m.hi 237 → m.v 33 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm450 m, perm456 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 4 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c275 (m : Model) : m.hi 237 → m.v 41 ≤ m.v 34 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm065 m, perm064 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c276 (m : Model) : ¬ m.hi 237 → m.v 34 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm064 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 0 6 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c277 (m : Model) : m.hi 237 → m.v 41 ≤ m.v 33 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm056 m, perm054 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c278 (m : Model) : ¬ m.hi 237 → m.v 33 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm054 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 0 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c279 (m : Model) : m.hi 237 → m.v 34 ≤ m.v 33 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm046 m, perm045 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c280 (m : Model) : ¬ m.hi 237 → m.v 33 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm045 m, perm046 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 0 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c281 (m : Model) : m.hi 466 → ¬ m.hi 467 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 5))

theorem c282 (m : Model) : m.hi 466 → m.v 123 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm342 m, perm341 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c283 (m : Model) : ¬ m.hi 466 → m.v 74 ≤ m.v 123 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm341 m, perm342 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 3 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c284 (m : Model) : m.hi 466 → m.v 123 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm243 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c285 (m : Model) : ¬ m.hi 466 → m.v 67 ≤ m.v 123 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm241 m, perm243 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 2 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c286 (m : Model) : m.hi 466 → m.v 123 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm234 m, perm231 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c287 (m : Model) : ¬ m.hi 466 → m.v 66 ≤ m.v 123 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm231 m, perm234 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 2 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c288 (m : Model) : m.hi 466 → m.v 74 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm143 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c289 (m : Model) : ¬ m.hi 466 → m.v 67 ≤ m.v 74 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm142 m, perm143 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 1 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c290 (m : Model) : m.hi 466 → m.v 74 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm134 m, perm132 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c291 (m : Model) : ¬ m.hi 466 → m.v 66 ≤ m.v 74 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm132 m, perm134 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c292 (m : Model) : m.hi 466 → m.v 67 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm124 m, perm123 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c293 (m : Model) : ¬ m.hi 466 → m.v 66 ≤ m.v 67 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm123 m, perm124 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c294 (m : Model) : m.hi 467 → ¬ m.hi 474 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c295 (m : Model) : m.hi 467 → ¬ m.hi 468 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 6))

theorem c296 (m : Model) : m.hi 467 → m.v 124 ≤ m.v 75 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm352 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c297 (m : Model) : ¬ m.hi 467 → m.v 75 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm351 m, perm352 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 3 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c298 (m : Model) : m.hi 467 → m.v 124 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm253 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c299 (m : Model) : ¬ m.hi 467 → m.v 68 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm251 m, perm253 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 2 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c300 (m : Model) : m.hi 467 → m.v 124 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm235 m, perm231 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c301 (m : Model) : ¬ m.hi 467 → m.v 66 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm231 m, perm235 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 2 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c302 (m : Model) : m.hi 467 → m.v 75 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm153 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c303 (m : Model) : ¬ m.hi 467 → m.v 68 ≤ m.v 75 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm152 m, perm153 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 1 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c304 (m : Model) : m.hi 467 → m.v 75 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm135 m, perm132 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c305 (m : Model) : ¬ m.hi 467 → m.v 66 ≤ m.v 75 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm132 m, perm135 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 1 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c306 (m : Model) : m.hi 467 → m.v 68 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm125 m, perm123 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c307 (m : Model) : ¬ m.hi 467 → m.v 66 ≤ m.v 68 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm123 m, perm125 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 1 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c308 (m : Model) : m.hi 468 → ¬ m.hi 475 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c309 (m : Model) : m.hi 468 → m.v 125 ≤ m.v 76 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm362 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c310 (m : Model) : ¬ m.hi 468 → m.v 76 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm361 m, perm362 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 3 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c311 (m : Model) : m.hi 468 → m.v 125 ≤ m.v 69 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm263 m, perm261 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c312 (m : Model) : ¬ m.hi 468 → m.v 69 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm261 m, perm263 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 2 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c313 (m : Model) : m.hi 468 → m.v 125 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm236 m, perm231 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c314 (m : Model) : ¬ m.hi 468 → m.v 66 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm231 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 2 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c315 (m : Model) : m.hi 468 → m.v 76 ≤ m.v 69 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm163 m, perm162 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c316 (m : Model) : ¬ m.hi 468 → m.v 69 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm162 m, perm163 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 1 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c317 (m : Model) : m.hi 468 → m.v 76 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm136 m, perm132 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c318 (m : Model) : ¬ m.hi 468 → m.v 66 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm132 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 1 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c319 (m : Model) : m.hi 468 → m.v 69 ≤ m.v 66 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm126 m, perm123 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c320 (m : Model) : ¬ m.hi 468 → m.v 66 ≤ m.v 69 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm123 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 1 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c321 (m : Model) : m.hi 474 → ¬ m.hi 523 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c322 (m : Model) : m.hi 474 → ¬ m.hi 475 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 6))

theorem c323 (m : Model) : m.hi 474 → m.v 131 ≤ m.v 82 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm452 m, perm451 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c324 (m : Model) : ¬ m.hi 474 → m.v 82 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm451 m, perm452 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 4 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c325 (m : Model) : m.hi 474 → m.v 131 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm254 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c326 (m : Model) : ¬ m.hi 474 → m.v 68 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm251 m, perm254 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 2 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c327 (m : Model) : m.hi 474 → m.v 131 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm245 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c328 (m : Model) : ¬ m.hi 474 → m.v 67 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm241 m, perm245 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 2 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c329 (m : Model) : m.hi 474 → m.v 82 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm154 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c330 (m : Model) : ¬ m.hi 474 → m.v 68 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm152 m, perm154 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 1 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c331 (m : Model) : m.hi 474 → m.v 82 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm145 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c332 (m : Model) : ¬ m.hi 474 → m.v 67 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm142 m, perm145 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 1 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c333 (m : Model) : m.hi 474 → m.v 68 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm125 m, perm124 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c334 (m : Model) : ¬ m.hi 474 → m.v 67 ≤ m.v 68 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm124 m, perm125 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 1 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c335 (m : Model) : m.hi 475 → ¬ m.hi 524 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c336 (m : Model) : m.hi 475 → ¬ m.hi 482 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c337 (m : Model) : m.hi 475 → m.v 132 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm462 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c338 (m : Model) : ¬ m.hi 475 → m.v 83 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm461 m, perm462 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 4 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c339 (m : Model) : m.hi 475 → m.v 132 ≤ m.v 69 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm264 m, perm261 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c340 (m : Model) : ¬ m.hi 475 → m.v 69 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm261 m, perm264 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 2 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c341 (m : Model) : m.hi 475 → m.v 132 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm246 m, perm241 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c342 (m : Model) : ¬ m.hi 475 → m.v 67 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm241 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 2 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c343 (m : Model) : m.hi 475 → m.v 83 ≤ m.v 69 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm164 m, perm162 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c344 (m : Model) : ¬ m.hi 475 → m.v 69 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm162 m, perm164 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 1 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c345 (m : Model) : m.hi 475 → m.v 83 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm146 m, perm142 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c346 (m : Model) : ¬ m.hi 475 → m.v 67 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm142 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 1 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c347 (m : Model) : m.hi 475 → m.v 69 ≤ m.v 67 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm126 m, perm124 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c348 (m : Model) : ¬ m.hi 475 → m.v 67 ≤ m.v 69 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm124 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 1 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c349 (m : Model) : m.hi 482 → ¬ m.hi 531 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c350 (m : Model) : m.hi 482 → m.v 139 ≤ m.v 90 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm561 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c351 (m : Model) : ¬ m.hi 482 → m.v 90 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm562 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 5 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c352 (m : Model) : m.hi 482 → m.v 139 ≤ m.v 69 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm261 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c353 (m : Model) : ¬ m.hi 482 → m.v 69 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm261 m, perm265 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 2 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c354 (m : Model) : m.hi 482 → m.v 139 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm251 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c355 (m : Model) : ¬ m.hi 482 → m.v 68 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm251 m, perm256 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c356 (m : Model) : m.hi 482 → m.v 90 ≤ m.v 69 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm162 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c357 (m : Model) : ¬ m.hi 482 → m.v 69 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm162 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 1 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c358 (m : Model) : m.hi 482 → m.v 90 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm152 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c359 (m : Model) : ¬ m.hi 482 → m.v 68 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm152 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 1 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c360 (m : Model) : m.hi 482 → m.v 69 ≤ m.v 68 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm126 m, perm125 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c361 (m : Model) : ¬ m.hi 482 → m.v 68 ≤ m.v 69 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm125 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 1 2 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c362 (m : Model) : m.hi 523 → ¬ m.hi 866 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c363 (m : Model) : m.hi 523 → ¬ m.hi 524 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 6))

theorem c364 (m : Model) : m.hi 523 → m.v 180 ≤ m.v 82 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm453 m, perm451 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c365 (m : Model) : ¬ m.hi 523 → m.v 82 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm451 m, perm453 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 4 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c366 (m : Model) : m.hi 523 → m.v 180 ≤ m.v 75 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm354 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c367 (m : Model) : ¬ m.hi 523 → m.v 75 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm351 m, perm354 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 3 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c368 (m : Model) : m.hi 523 → m.v 180 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm345 m, perm341 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c369 (m : Model) : ¬ m.hi 523 → m.v 74 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm341 m, perm345 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c370 (m : Model) : m.hi 523 → m.v 82 ≤ m.v 75 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm154 m, perm153 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c371 (m : Model) : ¬ m.hi 523 → m.v 75 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm153 m, perm154 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 1 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c372 (m : Model) : m.hi 523 → m.v 82 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm145 m, perm143 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c373 (m : Model) : ¬ m.hi 523 → m.v 74 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm143 m, perm145 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 1 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c374 (m : Model) : m.hi 523 → m.v 75 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm135 m, perm134 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c375 (m : Model) : ¬ m.hi 523 → m.v 74 ≤ m.v 75 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm134 m, perm135 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 1 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c376 (m : Model) : m.hi 524 → ¬ m.hi 867 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c377 (m : Model) : m.hi 524 → ¬ m.hi 531 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c378 (m : Model) : m.hi 524 → m.v 181 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm463 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c379 (m : Model) : ¬ m.hi 524 → m.v 83 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm461 m, perm463 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 4 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c380 (m : Model) : m.hi 524 → m.v 181 ≤ m.v 76 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm364 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c381 (m : Model) : ¬ m.hi 524 → m.v 76 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm361 m, perm364 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 3 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c382 (m : Model) : m.hi 524 → m.v 181 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm346 m, perm341 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c383 (m : Model) : ¬ m.hi 524 → m.v 74 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm341 m, perm346 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 3 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c384 (m : Model) : m.hi 524 → m.v 83 ≤ m.v 76 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm164 m, perm163 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c385 (m : Model) : ¬ m.hi 524 → m.v 76 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm163 m, perm164 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 1 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c386 (m : Model) : m.hi 524 → m.v 83 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm146 m, perm143 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c387 (m : Model) : ¬ m.hi 524 → m.v 74 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm143 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 1 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c388 (m : Model) : m.hi 524 → m.v 76 ≤ m.v 74 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm136 m, perm134 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c389 (m : Model) : ¬ m.hi 524 → m.v 74 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm134 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 1 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c390 (m : Model) : m.hi 531 → ¬ m.hi 874 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c391 (m : Model) : m.hi 531 → ¬ m.hi 580 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c392 (m : Model) : m.hi 531 → m.v 188 ≤ m.v 90 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm561 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c393 (m : Model) : ¬ m.hi 531 → m.v 90 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm563 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 5 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c394 (m : Model) : m.hi 531 → m.v 188 ≤ m.v 76 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm361 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c395 (m : Model) : ¬ m.hi 531 → m.v 76 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm361 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 3 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c396 (m : Model) : m.hi 531 → m.v 188 ≤ m.v 75 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm356 m, perm351 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c397 (m : Model) : ¬ m.hi 531 → m.v 75 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm351 m, perm356 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 3 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c398 (m : Model) : m.hi 531 → m.v 90 ≤ m.v 76 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm163 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c399 (m : Model) : ¬ m.hi 531 → m.v 76 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm163 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 1 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c400 (m : Model) : m.hi 531 → m.v 90 ≤ m.v 75 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm153 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c401 (m : Model) : ¬ m.hi 531 → m.v 75 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm153 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 1 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c402 (m : Model) : m.hi 531 → m.v 76 ≤ m.v 75 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm136 m, perm135 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c403 (m : Model) : ¬ m.hi 531 → m.v 75 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm135 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 1 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c404 (m : Model) : m.hi 580 → ¬ m.hi 923 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c405 (m : Model) : m.hi 580 → m.v 237 ≤ m.v 90 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm561 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c406 (m : Model) : ¬ m.hi 580 → m.v 90 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm564 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 5 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c407 (m : Model) : m.hi 580 → m.v 237 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm461 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c408 (m : Model) : ¬ m.hi 580 → m.v 83 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm461 m, perm465 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 4 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c410 (m : Model) : ¬ m.hi 580 → m.v 82 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm451 m, perm456 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 4 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c411 (m : Model) : m.hi 580 → m.v 90 ≤ m.v 83 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm164 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c413 (m : Model) : m.hi 580 → m.v 90 ≤ m.v 82 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm154 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c414 (m : Model) : ¬ m.hi 580 → m.v 82 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm154 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 1 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c415 (m : Model) : m.hi 580 → m.v 83 ≤ m.v 82 → False := by
  intro h alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm146 m, perm145 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c416 (m : Model) : ¬ m.hi 580 → m.v 82 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm145 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 1 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c417 (m : Model) : m.hi 866 → ¬ m.hi 867 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 6))

theorem c418 (m : Model) : m.hi 866 → m.v 180 ≤ m.v 131 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm453 m, perm452 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c419 (m : Model) : ¬ m.hi 866 → m.v 131 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm452 m, perm453 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 4 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c420 (m : Model) : m.hi 866 → m.v 180 ≤ m.v 124 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm354 m, perm352 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c421 (m : Model) : ¬ m.hi 866 → m.v 124 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm352 m, perm354 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 3 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c422 (m : Model) : m.hi 866 → m.v 180 ≤ m.v 123 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm345 m, perm342 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c423 (m : Model) : ¬ m.hi 866 → m.v 123 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm342 m, perm345 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c424 (m : Model) : m.hi 866 → m.v 131 ≤ m.v 124 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm254 m, perm253 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c425 (m : Model) : ¬ m.hi 866 → m.v 124 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm253 m, perm254 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 2 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c426 (m : Model) : m.hi 866 → m.v 131 ≤ m.v 123 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm245 m, perm243 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c427 (m : Model) : ¬ m.hi 866 → m.v 123 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm243 m, perm245 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 2 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c428 (m : Model) : m.hi 866 → m.v 124 ≤ m.v 123 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm235 m, perm234 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c429 (m : Model) : ¬ m.hi 866 → m.v 123 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm234 m, perm235 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 2 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c430 (m : Model) : m.hi 867 → ¬ m.hi 874 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c431 (m : Model) : m.hi 867 → m.v 181 ≤ m.v 132 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm463 m, perm462 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c432 (m : Model) : ¬ m.hi 867 → m.v 132 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm462 m, perm463 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 4 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c433 (m : Model) : m.hi 867 → m.v 181 ≤ m.v 125 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm364 m, perm362 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c434 (m : Model) : ¬ m.hi 867 → m.v 125 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm362 m, perm364 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 3 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c435 (m : Model) : m.hi 867 → m.v 181 ≤ m.v 123 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm346 m, perm342 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c436 (m : Model) : ¬ m.hi 867 → m.v 123 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm342 m, perm346 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 3 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c437 (m : Model) : m.hi 867 → m.v 132 ≤ m.v 125 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm264 m, perm263 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c438 (m : Model) : ¬ m.hi 867 → m.v 125 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm263 m, perm264 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 2 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c439 (m : Model) : m.hi 867 → m.v 132 ≤ m.v 123 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm246 m, perm243 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c440 (m : Model) : ¬ m.hi 867 → m.v 123 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm243 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 2 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c441 (m : Model) : m.hi 867 → m.v 125 ≤ m.v 123 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm236 m, perm234 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c442 (m : Model) : ¬ m.hi 867 → m.v 123 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm234 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c443 (m : Model) : m.hi 874 → ¬ m.hi 923 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c444 (m : Model) : m.hi 874 → m.v 188 ≤ m.v 139 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm562 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c445 (m : Model) : ¬ m.hi 874 → m.v 139 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm563 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 5 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c446 (m : Model) : m.hi 874 → m.v 188 ≤ m.v 125 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm362 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c447 (m : Model) : ¬ m.hi 874 → m.v 125 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm362 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 3 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c448 (m : Model) : m.hi 874 → m.v 188 ≤ m.v 124 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm356 m, perm352 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c449 (m : Model) : ¬ m.hi 874 → m.v 124 ≤ m.v 188 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm352 m, perm356 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 3 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c450 (m : Model) : m.hi 874 → m.v 139 ≤ m.v 125 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm263 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c452 (m : Model) : m.hi 874 → m.v 139 ≤ m.v 124 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm253 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c453 (m : Model) : ¬ m.hi 874 → m.v 124 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm253 m, perm256 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 2 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c454 (m : Model) : m.hi 874 → m.v 125 ≤ m.v 124 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm236 m, perm235 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c455 (m : Model) : ¬ m.hi 874 → m.v 124 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm235 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 2 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c457 (m : Model) : m.hi 923 → m.v 237 ≤ m.v 139 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm562 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c458 (m : Model) : ¬ m.hi 923 → m.v 139 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm564 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 5 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c459 (m : Model) : m.hi 923 → m.v 237 ≤ m.v 132 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm462 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c460 (m : Model) : ¬ m.hi 923 → m.v 132 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm462 m, perm465 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 4 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c461 (m : Model) : m.hi 923 → m.v 237 ≤ m.v 131 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm456 m, perm452 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c462 (m : Model) : ¬ m.hi 923 → m.v 131 ≤ m.v 237 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm452 m, perm456 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 4 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c463 (m : Model) : m.hi 923 → m.v 139 ≤ m.v 132 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm264 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c465 (m : Model) : m.hi 923 → m.v 139 ≤ m.v 131 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm254 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c467 (m : Model) : m.hi 923 → m.v 132 ≤ m.v 131 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm246 m, perm245 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c468 (m : Model) : ¬ m.hi 923 → m.v 131 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm245 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 2 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c469 (m : Model) : m.hi 1266 → m.v 237 ≤ m.v 188 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm563 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c471 (m : Model) : m.hi 1266 → m.v 237 ≤ m.v 181 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm463 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c473 (m : Model) : m.hi 1266 → m.v 237 ≤ m.v 180 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm456 m, perm453 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c475 (m : Model) : m.hi 1266 → m.v 188 ≤ m.v 181 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm364 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c477 (m : Model) : m.hi 1266 → m.v 188 ≤ m.v 180 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm356 m, perm354 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c479 (m : Model) : m.hi 1266 → m.v 181 ≤ m.v 180 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm346 m, perm345 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c481 (m : Model) : m.v 11 = m.v 123 → ¬ m.v 11 ≤ m.v 123 → False := neg_eq_left

theorem c482 (m : Model) : m.v 11 = m.v 123 → ¬ m.v 123 ≤ m.v 11 → False := neg_eq_right

theorem c483 (m : Model) : m.v 11 = m.v 123 → m.v 124 ≤ m.v 12 → False := by
  intro e alt
  rw [perm401 m, perm423 m] at e
  rw [perm523 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c484 (m : Model) : m.v 11 = m.v 123 → m.v 125 ≤ m.v 13 → False := by
  intro e alt
  rw [perm401 m, perm423 m] at e
  rw [perm623 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c485 (m : Model) : m.v 12 = m.v 124 → ¬ m.v 12 ≤ m.v 124 → False := neg_eq_left

theorem c486 (m : Model) : m.v 12 = m.v 124 → ¬ m.v 124 ≤ m.v 12 → False := neg_eq_right

theorem c487 (m : Model) : m.v 12 = m.v 124 → m.v 11 ≤ m.v 123 → False := by
  intro e alt
  rw [perm501 m, perm523 m] at e
  rw [perm401 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c488 (m : Model) : m.v 12 = m.v 124 → m.v 125 ≤ m.v 13 → False := by
  intro e alt
  rw [perm501 m, perm523 m] at e
  rw [perm623 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c489 (m : Model) : m.v 13 = m.v 125 → ¬ m.v 13 ≤ m.v 125 → False := neg_eq_left

theorem c490 (m : Model) : m.v 13 = m.v 125 → ¬ m.v 125 ≤ m.v 13 → False := neg_eq_right

theorem c496 (m : Model) : m.v 18 = m.v 74 → ¬ m.v 18 ≤ m.v 74 → False := neg_eq_left

theorem c497 (m : Model) : m.v 18 = m.v 74 → ¬ m.v 74 ≤ m.v 18 → False := neg_eq_right

theorem c498 (m : Model) : m.v 18 = m.v 74 → m.v 75 ≤ m.v 19 → False := by
  intro e alt
  rw [perm402 m, perm413 m] at e
  rw [perm513 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c499 (m : Model) : m.v 18 = m.v 74 → m.v 76 ≤ m.v 20 → False := by
  intro e alt
  rw [perm402 m, perm413 m] at e
  rw [perm613 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c500 (m : Model) : m.v 19 = m.v 75 → ¬ m.v 19 ≤ m.v 75 → False := neg_eq_left

theorem c501 (m : Model) : m.v 19 = m.v 75 → ¬ m.v 75 ≤ m.v 19 → False := neg_eq_right

theorem c502 (m : Model) : m.v 19 = m.v 75 → m.v 18 ≤ m.v 74 → False := by
  intro e alt
  rw [perm502 m, perm513 m] at e
  rw [perm402 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c503 (m : Model) : m.v 19 = m.v 75 → m.v 76 ≤ m.v 20 → False := by
  intro e alt
  rw [perm502 m, perm513 m] at e
  rw [perm613 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c504 (m : Model) : m.v 20 = m.v 76 → ¬ m.v 20 ≤ m.v 76 → False := neg_eq_left

theorem c505 (m : Model) : m.v 20 = m.v 76 → ¬ m.v 76 ≤ m.v 20 → False := neg_eq_right

theorem c506 (m : Model) : m.v 20 = m.v 76 → m.v 18 ≤ m.v 74 → False := by
  intro e alt
  rw [perm602 m, perm613 m] at e
  rw [perm402 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c509 (m : Model) : m.v 18 = m.v 74 → m.v 20 = m.v 76 → False := by
  intro e e₂
  rw [perm402 m, perm413 m] at e
  rw [perm602 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c510 (m : Model) : m.v 19 = m.v 75 → m.v 20 = m.v 76 → False := by
  intro e e₂
  rw [perm502 m, perm513 m] at e
  rw [perm602 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)


end RectangularCircumradii.Signed.SevenMix
