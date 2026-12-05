import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c3 (m : Model) : ¬ m.hi 66 → m.v 17 ≤ m.v 66 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm230 m, perm231 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 2 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c5 (m : Model) : ¬ m.hi 66 → m.v 10 ≤ m.v 66 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm130 m, perm132 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c7 (m : Model) : ¬ m.hi 66 → m.v 9 ≤ m.v 66 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm120 m, perm123 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c9 (m : Model) : ¬ m.hi 66 → m.v 10 ≤ m.v 17 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm031 m, perm032 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c11 (m : Model) : ¬ m.hi 66 → m.v 9 ≤ m.v 17 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm021 m, perm023 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c13 (m : Model) : ¬ m.hi 66 → m.v 9 ≤ m.v 10 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm012 m, perm013 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c14 (m : Model) : m.hi 67 → ¬ m.hi 74 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4))

theorem c15 (m : Model) : m.hi 67 → ¬ m.hi 68 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 5))

theorem c16 (m : Model) : m.hi 67 → m.v 67 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm241 m, perm240 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c17 (m : Model) : ¬ m.hi 67 → m.v 18 ≤ m.v 67 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm240 m, perm241 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 2 4 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c19 (m : Model) : ¬ m.hi 67 → m.v 11 ≤ m.v 67 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm140 m, perm142 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 1 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c20 (m : Model) : m.hi 67 → m.v 67 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm124 m, perm120 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c21 (m : Model) : ¬ m.hi 67 → m.v 9 ≤ m.v 67 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm120 m, perm124 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 1 2 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c22 (m : Model) : m.hi 67 → m.v 18 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm042 m, perm041 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c23 (m : Model) : ¬ m.hi 67 → m.v 11 ≤ m.v 18 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm041 m, perm042 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 0 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c24 (m : Model) : m.hi 67 → m.v 18 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm024 m, perm021 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c25 (m : Model) : ¬ m.hi 67 → m.v 9 ≤ m.v 18 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm021 m, perm024 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c26 (m : Model) : m.hi 67 → m.v 11 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm014 m, perm012 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c27 (m : Model) : ¬ m.hi 67 → m.v 9 ≤ m.v 11 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm012 m, perm014 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c28 (m : Model) : m.hi 68 → ¬ m.hi 75 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5))

theorem c29 (m : Model) : m.hi 68 → ¬ m.hi 69 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (5 : Fin 7) ≤ 6))

theorem c30 (m : Model) : m.hi 68 → m.v 68 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm251 m, perm250 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c31 (m : Model) : ¬ m.hi 68 → m.v 19 ≤ m.v 68 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm250 m, perm251 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 2 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c32 (m : Model) : m.hi 68 → m.v 68 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm152 m, perm150 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c33 (m : Model) : ¬ m.hi 68 → m.v 12 ≤ m.v 68 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm150 m, perm152 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 1 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c34 (m : Model) : m.hi 68 → m.v 68 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm125 m, perm120 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c36 (m : Model) : m.hi 68 → m.v 19 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm052 m, perm051 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c37 (m : Model) : ¬ m.hi 68 → m.v 12 ≤ m.v 19 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm051 m, perm052 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 0 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c38 (m : Model) : m.hi 68 → m.v 19 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm025 m, perm021 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c39 (m : Model) : ¬ m.hi 68 → m.v 9 ≤ m.v 19 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm021 m, perm025 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c40 (m : Model) : m.hi 68 → m.v 12 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm015 m, perm012 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c41 (m : Model) : ¬ m.hi 68 → m.v 9 ≤ m.v 12 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm012 m, perm015 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 0 1 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c42 (m : Model) : m.hi 69 → ¬ m.hi 76 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 3) (by decide : (6 : Fin 7) ≤ 6))

theorem c43 (m : Model) : m.hi 69 → m.v 69 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm261 m, perm260 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c44 (m : Model) : ¬ m.hi 69 → m.v 20 ≤ m.v 69 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm260 m, perm261 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 2 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c45 (m : Model) : m.hi 69 → m.v 69 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm162 m, perm160 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c46 (m : Model) : ¬ m.hi 69 → m.v 13 ≤ m.v 69 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm160 m, perm162 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 1 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c47 (m : Model) : m.hi 69 → m.v 69 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm126 m, perm120 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c48 (m : Model) : ¬ m.hi 69 → m.v 9 ≤ m.v 69 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm120 m, perm126 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 1 2 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c49 (m : Model) : m.hi 69 → m.v 20 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm062 m, perm061 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c50 (m : Model) : ¬ m.hi 69 → m.v 13 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm061 m, perm062 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 7) < 2))
  · exact m.nu 0 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c51 (m : Model) : m.hi 69 → m.v 20 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm026 m, perm021 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c52 (m : Model) : ¬ m.hi 69 → m.v 9 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm021 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 0 2 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c53 (m : Model) : m.hi 69 → m.v 13 ≤ m.v 9 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm016 m, perm012 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c54 (m : Model) : ¬ m.hi 69 → m.v 9 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm012 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 0 1 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c55 (m : Model) : m.hi 74 → ¬ m.hi 123 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4))

theorem c56 (m : Model) : m.hi 74 → ¬ m.hi 75 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 5))

theorem c57 (m : Model) : m.hi 74 → m.v 74 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm341 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c58 (m : Model) : ¬ m.hi 74 → m.v 25 ≤ m.v 74 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm340 m, perm341 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 3 4 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c59 (m : Model) : m.hi 74 → m.v 74 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm143 m, perm140 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c60 (m : Model) : ¬ m.hi 74 → m.v 11 ≤ m.v 74 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm140 m, perm143 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 1 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c61 (m : Model) : m.hi 74 → m.v 74 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm134 m, perm130 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c62 (m : Model) : ¬ m.hi 74 → m.v 10 ≤ m.v 74 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm130 m, perm134 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 1 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c63 (m : Model) : m.hi 74 → m.v 25 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm043 m, perm041 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c64 (m : Model) : ¬ m.hi 74 → m.v 11 ≤ m.v 25 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm041 m, perm043 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 0 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c65 (m : Model) : m.hi 74 → m.v 25 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm034 m, perm031 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c66 (m : Model) : ¬ m.hi 74 → m.v 10 ≤ m.v 25 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm031 m, perm034 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c68 (m : Model) : ¬ m.hi 74 → m.v 10 ≤ m.v 11 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm013 m, perm014 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 0 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c69 (m : Model) : m.hi 75 → ¬ m.hi 124 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5))

theorem c70 (m : Model) : m.hi 75 → ¬ m.hi 82 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c71 (m : Model) : m.hi 75 → ¬ m.hi 76 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 6))

theorem c72 (m : Model) : m.hi 75 → m.v 75 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm351 m, perm350 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c73 (m : Model) : ¬ m.hi 75 → m.v 26 ≤ m.v 75 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm350 m, perm351 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 3 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c74 (m : Model) : m.hi 75 → m.v 75 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm153 m, perm150 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c75 (m : Model) : ¬ m.hi 75 → m.v 12 ≤ m.v 75 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm150 m, perm153 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 1 5 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c76 (m : Model) : m.hi 75 → m.v 75 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm135 m, perm130 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c77 (m : Model) : ¬ m.hi 75 → m.v 10 ≤ m.v 75 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm130 m, perm135 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 1 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c78 (m : Model) : m.hi 75 → m.v 26 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm053 m, perm051 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c79 (m : Model) : ¬ m.hi 75 → m.v 12 ≤ m.v 26 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm051 m, perm053 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 0 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c80 (m : Model) : m.hi 75 → m.v 26 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm035 m, perm031 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c81 (m : Model) : ¬ m.hi 75 → m.v 10 ≤ m.v 26 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm031 m, perm035 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 0 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c82 (m : Model) : m.hi 75 → m.v 12 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm015 m, perm013 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c83 (m : Model) : ¬ m.hi 75 → m.v 10 ≤ m.v 12 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm013 m, perm015 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 0 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c84 (m : Model) : m.hi 76 → ¬ m.hi 125 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (6 : Fin 7) ≤ 6))

theorem c85 (m : Model) : m.hi 76 → ¬ m.hi 83 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c86 (m : Model) : m.hi 76 → m.v 76 ≤ m.v 27 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm361 m, perm360 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c87 (m : Model) : ¬ m.hi 76 → m.v 27 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm360 m, perm361 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 3 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c88 (m : Model) : m.hi 76 → m.v 76 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm163 m, perm160 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c89 (m : Model) : ¬ m.hi 76 → m.v 13 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm160 m, perm163 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 1 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c90 (m : Model) : m.hi 76 → m.v 76 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm136 m, perm130 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c91 (m : Model) : ¬ m.hi 76 → m.v 10 ≤ m.v 76 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm130 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 1 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c92 (m : Model) : m.hi 76 → m.v 27 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm063 m, perm061 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c93 (m : Model) : ¬ m.hi 76 → m.v 13 ≤ m.v 27 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm061 m, perm063 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 7) < 3))
  · exact m.nu 0 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c94 (m : Model) : m.hi 76 → m.v 27 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm036 m, perm031 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c95 (m : Model) : ¬ m.hi 76 → m.v 10 ≤ m.v 27 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm031 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 0 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c96 (m : Model) : m.hi 76 → m.v 13 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm016 m, perm013 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c97 (m : Model) : ¬ m.hi 76 → m.v 10 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm013 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 0 1 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c98 (m : Model) : m.hi 82 → ¬ m.hi 131 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c99 (m : Model) : m.hi 82 → ¬ m.hi 83 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 6))

theorem c100 (m : Model) : m.hi 82 → m.v 82 ≤ m.v 33 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm451 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c101 (m : Model) : ¬ m.hi 82 → m.v 33 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm450 m, perm451 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 4 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c102 (m : Model) : m.hi 82 → m.v 82 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm154 m, perm150 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c103 (m : Model) : ¬ m.hi 82 → m.v 12 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm150 m, perm154 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 1 5 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c104 (m : Model) : m.hi 82 → m.v 82 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm145 m, perm140 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c105 (m : Model) : ¬ m.hi 82 → m.v 11 ≤ m.v 82 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm140 m, perm145 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 1 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c106 (m : Model) : m.hi 82 → m.v 33 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm054 m, perm051 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c107 (m : Model) : ¬ m.hi 82 → m.v 12 ≤ m.v 33 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm051 m, perm054 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 0 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c108 (m : Model) : m.hi 82 → m.v 33 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm045 m, perm041 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c109 (m : Model) : ¬ m.hi 82 → m.v 11 ≤ m.v 33 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm041 m, perm045 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 0 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c110 (m : Model) : m.hi 82 → m.v 12 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm015 m, perm014 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c111 (m : Model) : ¬ m.hi 82 → m.v 11 ≤ m.v 12 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm014 m, perm015 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 0 1 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c112 (m : Model) : m.hi 83 → ¬ m.hi 132 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c113 (m : Model) : m.hi 83 → ¬ m.hi 90 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 1) (by decide : (4 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c114 (m : Model) : m.hi 83 → m.v 83 ≤ m.v 34 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm461 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c115 (m : Model) : ¬ m.hi 83 → m.v 34 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm460 m, perm461 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 4 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c116 (m : Model) : m.hi 83 → m.v 83 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm164 m, perm160 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c117 (m : Model) : ¬ m.hi 83 → m.v 13 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm160 m, perm164 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 1 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c118 (m : Model) : m.hi 83 → m.v 83 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm146 m, perm140 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c119 (m : Model) : ¬ m.hi 83 → m.v 11 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm140 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 1 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c120 (m : Model) : m.hi 83 → m.v 34 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm064 m, perm061 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c121 (m : Model) : ¬ m.hi 83 → m.v 13 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm061 m, perm064 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 7) < 4))
  · exact m.nu 0 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c122 (m : Model) : m.hi 83 → m.v 34 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm046 m, perm041 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c123 (m : Model) : ¬ m.hi 83 → m.v 11 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm041 m, perm046 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 0 4 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c124 (m : Model) : m.hi 83 → m.v 13 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm016 m, perm014 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c125 (m : Model) : ¬ m.hi 83 → m.v 11 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm014 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 0 1 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c126 (m : Model) : m.hi 90 → ¬ m.hi 139 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (1 : Fin 7) ≤ 2) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c127 (m : Model) : m.hi 90 → m.v 90 ≤ m.v 41 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm561 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c128 (m : Model) : ¬ m.hi 90 → m.v 41 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm561 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 7) < 1))
  · exact m.nu 5 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c129 (m : Model) : m.hi 90 → m.v 90 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm165 m, perm160 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c130 (m : Model) : ¬ m.hi 90 → m.v 13 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm160 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 1 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c131 (m : Model) : m.hi 90 → m.v 90 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm156 m, perm150 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c132 (m : Model) : ¬ m.hi 90 → m.v 12 ≤ m.v 90 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm150 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 1 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c133 (m : Model) : m.hi 90 → m.v 41 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm065 m, perm061 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c134 (m : Model) : ¬ m.hi 90 → m.v 13 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm061 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 7) < 5))
  · exact m.nu 0 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c135 (m : Model) : m.hi 90 → m.v 41 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm056 m, perm051 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c136 (m : Model) : ¬ m.hi 90 → m.v 12 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm051 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 7) < 6))
  · exact m.nu 0 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c137 (m : Model) : m.hi 90 → m.v 13 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm016 m, perm015 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c138 (m : Model) : ¬ m.hi 90 → m.v 12 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm015 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 0 1 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c139 (m : Model) : m.hi 123 → ¬ m.hi 466 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4))

theorem c140 (m : Model) : m.hi 123 → ¬ m.hi 124 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 5))

theorem c141 (m : Model) : m.hi 123 → m.v 123 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm342 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c142 (m : Model) : ¬ m.hi 123 → m.v 25 ≤ m.v 123 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm340 m, perm342 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 3 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c144 (m : Model) : ¬ m.hi 123 → m.v 18 ≤ m.v 123 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm240 m, perm243 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 2 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c145 (m : Model) : m.hi 123 → m.v 123 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm234 m, perm230 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c146 (m : Model) : ¬ m.hi 123 → m.v 17 ≤ m.v 123 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm230 m, perm234 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c147 (m : Model) : m.hi 123 → m.v 25 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm043 m, perm042 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c148 (m : Model) : ¬ m.hi 123 → m.v 18 ≤ m.v 25 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm042 m, perm043 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 0 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c149 (m : Model) : m.hi 123 → m.v 25 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm034 m, perm032 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c150 (m : Model) : ¬ m.hi 123 → m.v 17 ≤ m.v 25 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm032 m, perm034 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c151 (m : Model) : m.hi 123 → m.v 18 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm024 m, perm023 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c152 (m : Model) : ¬ m.hi 123 → m.v 17 ≤ m.v 18 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm023 m, perm024 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 0 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c153 (m : Model) : m.hi 124 → ¬ m.hi 467 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5))

theorem c154 (m : Model) : m.hi 124 → ¬ m.hi 131 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c155 (m : Model) : m.hi 124 → ¬ m.hi 125 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 6))

theorem c156 (m : Model) : m.hi 124 → m.v 124 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm352 m, perm350 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c157 (m : Model) : ¬ m.hi 124 → m.v 26 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm350 m, perm352 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 3 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c158 (m : Model) : m.hi 124 → m.v 124 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm253 m, perm250 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c159 (m : Model) : ¬ m.hi 124 → m.v 19 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm250 m, perm253 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 2 5 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c160 (m : Model) : m.hi 124 → m.v 124 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm235 m, perm230 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c161 (m : Model) : ¬ m.hi 124 → m.v 17 ≤ m.v 124 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm230 m, perm235 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 2 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c162 (m : Model) : m.hi 124 → m.v 26 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm053 m, perm052 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c163 (m : Model) : ¬ m.hi 124 → m.v 19 ≤ m.v 26 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm052 m, perm053 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 0 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c164 (m : Model) : m.hi 124 → m.v 26 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm035 m, perm032 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c165 (m : Model) : ¬ m.hi 124 → m.v 17 ≤ m.v 26 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm032 m, perm035 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 0 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c166 (m : Model) : m.hi 124 → m.v 19 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm025 m, perm023 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c167 (m : Model) : ¬ m.hi 124 → m.v 17 ≤ m.v 19 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  rw [perm023 m, perm025 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 0 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c168 (m : Model) : m.hi 125 → ¬ m.hi 468 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 3) (by decide : (6 : Fin 7) ≤ 6))

theorem c169 (m : Model) : m.hi 125 → ¬ m.hi 132 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 2) (by decide : (3 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c170 (m : Model) : m.hi 125 → m.v 125 ≤ m.v 27 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm362 m, perm360 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c171 (m : Model) : ¬ m.hi 125 → m.v 27 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm360 m, perm362 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 3 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c172 (m : Model) : m.hi 125 → m.v 125 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm263 m, perm260 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c173 (m : Model) : ¬ m.hi 125 → m.v 20 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm260 m, perm263 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 2 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c174 (m : Model) : m.hi 125 → m.v 125 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm236 m, perm230 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c175 (m : Model) : ¬ m.hi 125 → m.v 17 ≤ m.v 125 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm230 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 2 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c176 (m : Model) : m.hi 125 → m.v 27 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm063 m, perm062 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c177 (m : Model) : ¬ m.hi 125 → m.v 20 ≤ m.v 27 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm062 m, perm063 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 7) < 3))
  · exact m.nu 0 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c178 (m : Model) : m.hi 125 → m.v 27 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm036 m, perm032 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c179 (m : Model) : ¬ m.hi 125 → m.v 17 ≤ m.v 27 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm032 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 0 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c180 (m : Model) : m.hi 125 → m.v 20 ≤ m.v 17 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm026 m, perm023 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c181 (m : Model) : ¬ m.hi 125 → m.v 17 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  rw [perm023 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 0 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c182 (m : Model) : m.hi 131 → ¬ m.hi 474 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c183 (m : Model) : m.hi 131 → ¬ m.hi 180 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c184 (m : Model) : m.hi 131 → ¬ m.hi 132 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 6))

theorem c185 (m : Model) : m.hi 131 → m.v 131 ≤ m.v 33 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm452 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c186 (m : Model) : ¬ m.hi 131 → m.v 33 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm450 m, perm452 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 4 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c187 (m : Model) : m.hi 131 → m.v 131 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm254 m, perm250 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c188 (m : Model) : ¬ m.hi 131 → m.v 19 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm250 m, perm254 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 2 5 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c189 (m : Model) : m.hi 131 → m.v 131 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm245 m, perm240 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c190 (m : Model) : ¬ m.hi 131 → m.v 18 ≤ m.v 131 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm240 m, perm245 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 2 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c191 (m : Model) : m.hi 131 → m.v 33 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm054 m, perm052 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c192 (m : Model) : ¬ m.hi 131 → m.v 19 ≤ m.v 33 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm052 m, perm054 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 0 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c193 (m : Model) : m.hi 131 → m.v 33 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm045 m, perm042 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c194 (m : Model) : ¬ m.hi 131 → m.v 18 ≤ m.v 33 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm042 m, perm045 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 0 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c195 (m : Model) : m.hi 131 → m.v 19 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm025 m, perm024 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c196 (m : Model) : ¬ m.hi 131 → m.v 18 ≤ m.v 19 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  rw [perm024 m, perm025 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 0 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c197 (m : Model) : m.hi 132 → ¬ m.hi 475 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c198 (m : Model) : m.hi 132 → ¬ m.hi 181 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c199 (m : Model) : m.hi 132 → ¬ m.hi 139 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 2) (by decide : (4 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c200 (m : Model) : m.hi 132 → m.v 132 ≤ m.v 34 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm462 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c201 (m : Model) : ¬ m.hi 132 → m.v 34 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm460 m, perm462 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 4 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c202 (m : Model) : m.hi 132 → m.v 132 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm264 m, perm260 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c203 (m : Model) : ¬ m.hi 132 → m.v 20 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm260 m, perm264 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 2 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c204 (m : Model) : m.hi 132 → m.v 132 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm246 m, perm240 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c205 (m : Model) : ¬ m.hi 132 → m.v 18 ≤ m.v 132 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm240 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 2 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c206 (m : Model) : m.hi 132 → m.v 34 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm064 m, perm062 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c207 (m : Model) : ¬ m.hi 132 → m.v 20 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm062 m, perm064 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 7) < 4))
  · exact m.nu 0 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c208 (m : Model) : m.hi 132 → m.v 34 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm046 m, perm042 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c209 (m : Model) : ¬ m.hi 132 → m.v 18 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm042 m, perm046 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 0 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c210 (m : Model) : m.hi 132 → m.v 20 ≤ m.v 18 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm026 m, perm024 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c211 (m : Model) : ¬ m.hi 132 → m.v 18 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  rw [perm024 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 7) < 6))
  · exact m.nu 0 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c212 (m : Model) : m.hi 139 → ¬ m.hi 482 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (2 : Fin 7) ≤ 2) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c213 (m : Model) : m.hi 139 → ¬ m.hi 188 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (2 : Fin 7) ≤ 3) (by decide : (5 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c214 (m : Model) : m.hi 139 → m.v 139 ≤ m.v 41 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm560 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c215 (m : Model) : ¬ m.hi 139 → m.v 41 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm562 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 7) < 2))
  · exact m.nu 5 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c216 (m : Model) : m.hi 139 → m.v 139 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm260 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c217 (m : Model) : ¬ m.hi 139 → m.v 20 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm260 m, perm265 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 2 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c218 (m : Model) : m.hi 139 → m.v 139 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm250 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c219 (m : Model) : ¬ m.hi 139 → m.v 19 ≤ m.v 139 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm250 m, perm256 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 2 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c220 (m : Model) : m.hi 139 → m.v 41 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm065 m, perm062 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c221 (m : Model) : ¬ m.hi 139 → m.v 20 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm062 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 7) < 5))
  · exact m.nu 0 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c222 (m : Model) : m.hi 139 → m.v 41 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm056 m, perm052 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c223 (m : Model) : ¬ m.hi 139 → m.v 19 ≤ m.v 41 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm052 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 7) < 6))
  · exact m.nu 0 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c224 (m : Model) : m.hi 139 → m.v 20 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm026 m, perm025 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c225 (m : Model) : ¬ m.hi 139 → m.v 19 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  rw [perm025 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 7) < 6))
  · exact m.nu 0 2 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c226 (m : Model) : m.hi 180 → ¬ m.hi 523 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 5))

theorem c227 (m : Model) : m.hi 180 → ¬ m.hi 181 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (5 : Fin 7) ≤ 6))

theorem c228 (m : Model) : m.hi 180 → m.v 180 ≤ m.v 33 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm453 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c229 (m : Model) : ¬ m.hi 180 → m.v 33 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm450 m, perm453 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 4 5 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c230 (m : Model) : m.hi 180 → m.v 180 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm354 m, perm350 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c231 (m : Model) : ¬ m.hi 180 → m.v 26 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm350 m, perm354 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 3 5 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c232 (m : Model) : m.hi 180 → m.v 180 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm345 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c233 (m : Model) : ¬ m.hi 180 → m.v 25 ≤ m.v 180 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm340 m, perm345 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 7) < 5))
  · exact m.nu 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c234 (m : Model) : m.hi 180 → m.v 33 ≤ m.v 26 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm054 m, perm053 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c235 (m : Model) : ¬ m.hi 180 → m.v 26 ≤ m.v 33 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm053 m, perm054 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 0 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c236 (m : Model) : m.hi 180 → m.v 33 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm045 m, perm043 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c237 (m : Model) : ¬ m.hi 180 → m.v 25 ≤ m.v 33 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm043 m, perm045 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 7) < 5))
  · exact m.nu 0 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c238 (m : Model) : m.hi 180 → m.v 26 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm035 m, perm034 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c239 (m : Model) : ¬ m.hi 180 → m.v 25 ≤ m.v 26 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm034 m, perm035 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 7) < 5))
  · exact m.nu 0 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c240 (m : Model) : m.hi 181 → ¬ m.hi 524 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 1) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 4) (by decide : (6 : Fin 7) ≤ 6))

theorem c241 (m : Model) : m.hi 181 → ¬ m.hi 188 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 7) ≤ 0) (by decide : (3 : Fin 7) ≤ 3) (by decide : (4 : Fin 7) ≤ 5) (by decide : (6 : Fin 7) ≤ 6))

theorem c242 (m : Model) : m.hi 181 → m.v 181 ≤ m.v 34 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm463 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c243 (m : Model) : ¬ m.hi 181 → m.v 34 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm460 m, perm463 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 7) < 3))
  · exact m.nu 4 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c244 (m : Model) : m.hi 181 → m.v 181 ≤ m.v 27 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm364 m, perm360 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c245 (m : Model) : ¬ m.hi 181 → m.v 27 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm360 m, perm364 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 7) < 4))
  · exact m.nu 3 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c246 (m : Model) : m.hi 181 → m.v 181 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm346 m, perm340 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c247 (m : Model) : ¬ m.hi 181 → m.v 25 ≤ m.v 181 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm340 m, perm346 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 7) < 6))
  · exact m.nu 3 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c248 (m : Model) : m.hi 181 → m.v 34 ≤ m.v 27 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm064 m, perm063 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c249 (m : Model) : ¬ m.hi 181 → m.v 27 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm063 m, perm064 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 7) < 4))
  · exact m.nu 0 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c250 (m : Model) : m.hi 181 → m.v 34 ≤ m.v 25 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm046 m, perm043 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c251 (m : Model) : ¬ m.hi 181 → m.v 25 ≤ m.v 34 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm043 m, perm046 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 7) < 6))
  · exact m.nu 0 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.SevenMix
