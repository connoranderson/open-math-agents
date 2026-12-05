import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1 (m : Model) : m.hi 83 → ¬ m.hi 84 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4))

theorem c3 (m : Model) : ¬ m.hi 83 → m.v 19 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm230 m, perm231 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 2 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c5 (m : Model) : ¬ m.hi 83 → m.v 11 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm130 m, perm132 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c7 (m : Model) : ¬ m.hi 83 → m.v 10 ≤ m.v 83 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm120 m, perm123 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c13 (m : Model) : ¬ m.hi 83 → m.v 10 ≤ m.v 11 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 3 at h
  rw [perm012 m, perm013 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c14 (m : Model) : m.hi 84 → ¬ m.hi 92 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4))

theorem c15 (m : Model) : m.hi 84 → ¬ m.hi 85 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5))

theorem c17 (m : Model) : ¬ m.hi 84 → m.v 20 ≤ m.v 84 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm240 m, perm241 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 2 4 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c19 (m : Model) : ¬ m.hi 84 → m.v 12 ≤ m.v 84 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm140 m, perm142 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 1 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c23 (m : Model) : ¬ m.hi 84 → m.v 12 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm041 m, perm042 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 0 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c25 (m : Model) : ¬ m.hi 84 → m.v 10 ≤ m.v 20 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm021 m, perm024 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c27 (m : Model) : ¬ m.hi 84 → m.v 10 ≤ m.v 12 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at h
  rw [perm012 m, perm014 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c28 (m : Model) : m.hi 85 → ¬ m.hi 93 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5))

theorem c29 (m : Model) : m.hi 85 → ¬ m.hi 86 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 6))

theorem c31 (m : Model) : ¬ m.hi 85 → m.v 21 ≤ m.v 85 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm250 m, perm251 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 2 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c33 (m : Model) : ¬ m.hi 85 → m.v 13 ≤ m.v 85 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm150 m, perm152 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 1 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c37 (m : Model) : ¬ m.hi 85 → m.v 13 ≤ m.v 21 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm051 m, perm052 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 0 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c39 (m : Model) : ¬ m.hi 85 → m.v 10 ≤ m.v 21 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm021 m, perm025 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c41 (m : Model) : ¬ m.hi 85 → m.v 10 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at h
  rw [perm012 m, perm015 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 0 1 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c42 (m : Model) : m.hi 86 → ¬ m.hi 94 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6))

theorem c43 (m : Model) : m.hi 86 → ¬ m.hi 87 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (6 : Fin 8) ≤ 7))

theorem c45 (m : Model) : ¬ m.hi 86 → m.v 22 ≤ m.v 86 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm260 m, perm261 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 2 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c47 (m : Model) : ¬ m.hi 86 → m.v 14 ≤ m.v 86 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm160 m, perm162 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 1 6 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c51 (m : Model) : ¬ m.hi 86 → m.v 14 ≤ m.v 22 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm061 m, perm062 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 0 6 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c53 (m : Model) : ¬ m.hi 86 → m.v 10 ≤ m.v 22 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm021 m, perm026 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 0 2 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c55 (m : Model) : ¬ m.hi 86 → m.v 10 ≤ m.v 14 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  rw [perm012 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 0 1 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c56 (m : Model) : m.hi 87 → ¬ m.hi 95 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (7 : Fin 8) ≤ 7))

theorem c57 (m : Model) : m.hi 87 → m.v 87 ≤ m.v 23 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm271 m, perm270 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c58 (m : Model) : ¬ m.hi 87 → m.v 23 ≤ m.v 87 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm270 m, perm271 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 2 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c60 (m : Model) : ¬ m.hi 87 → m.v 15 ≤ m.v 87 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm170 m, perm172 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 1 7 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c64 (m : Model) : ¬ m.hi 87 → m.v 15 ≤ m.v 23 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm071 m, perm072 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord (by decide : (1 : Fin 8) < 2))
  · exact m.nu 0 7 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c66 (m : Model) : ¬ m.hi 87 → m.v 10 ≤ m.v 23 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm021 m, perm027 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 0 2 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c67 (m : Model) : m.hi 87 → m.v 15 ≤ m.v 10 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm017 m, perm012 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c68 (m : Model) : ¬ m.hi 87 → m.v 10 ≤ m.v 15 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  rw [perm012 m, perm017 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 0 1 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c69 (m : Model) : m.hi 92 → ¬ m.hi 156 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4))

theorem c70 (m : Model) : m.hi 92 → ¬ m.hi 93 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5))

theorem c72 (m : Model) : ¬ m.hi 92 → m.v 28 ≤ m.v 92 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm340 m, perm341 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 3 4 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c74 (m : Model) : ¬ m.hi 92 → m.v 12 ≤ m.v 92 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm140 m, perm143 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 1 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c78 (m : Model) : ¬ m.hi 92 → m.v 12 ≤ m.v 28 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm041 m, perm043 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 0 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c80 (m : Model) : ¬ m.hi 92 → m.v 11 ≤ m.v 28 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm031 m, perm034 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c82 (m : Model) : ¬ m.hi 92 → m.v 11 ≤ m.v 12 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at h
  rw [perm013 m, perm014 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 0 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c84 (m : Model) : m.hi 93 → ¬ m.hi 101 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c85 (m : Model) : m.hi 93 → ¬ m.hi 94 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6))

theorem c86 (m : Model) : m.hi 93 → m.v 93 ≤ m.v 29 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm351 m, perm350 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c87 (m : Model) : ¬ m.hi 93 → m.v 29 ≤ m.v 93 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm350 m, perm351 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 3 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c89 (m : Model) : ¬ m.hi 93 → m.v 13 ≤ m.v 93 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm150 m, perm153 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 1 5 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c91 (m : Model) : ¬ m.hi 93 → m.v 11 ≤ m.v 93 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm130 m, perm135 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 1 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c93 (m : Model) : ¬ m.hi 93 → m.v 13 ≤ m.v 29 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm051 m, perm053 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 0 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c95 (m : Model) : ¬ m.hi 93 → m.v 11 ≤ m.v 29 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm031 m, perm035 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 0 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c97 (m : Model) : ¬ m.hi 93 → m.v 11 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at h
  rw [perm013 m, perm015 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 0 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c98 (m : Model) : m.hi 94 → ¬ m.hi 158 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6))

theorem c99 (m : Model) : m.hi 94 → ¬ m.hi 102 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c100 (m : Model) : m.hi 94 → ¬ m.hi 95 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 7))

theorem c101 (m : Model) : m.hi 94 → m.v 94 ≤ m.v 30 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm361 m, perm360 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c102 (m : Model) : ¬ m.hi 94 → m.v 30 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm360 m, perm361 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 3 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c104 (m : Model) : ¬ m.hi 94 → m.v 14 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm160 m, perm163 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 1 6 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c106 (m : Model) : ¬ m.hi 94 → m.v 11 ≤ m.v 94 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm130 m, perm136 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 1 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c108 (m : Model) : ¬ m.hi 94 → m.v 14 ≤ m.v 30 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm061 m, perm063 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 0 6 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c110 (m : Model) : ¬ m.hi 94 → m.v 11 ≤ m.v 30 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm031 m, perm036 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 0 3 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c112 (m : Model) : ¬ m.hi 94 → m.v 11 ≤ m.v 14 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  rw [perm013 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 0 1 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c113 (m : Model) : m.hi 95 → ¬ m.hi 159 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (7 : Fin 8) ≤ 7))

theorem c115 (m : Model) : m.hi 95 → m.v 95 ≤ m.v 31 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm371 m, perm370 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c116 (m : Model) : ¬ m.hi 95 → m.v 31 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm370 m, perm371 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 3 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c118 (m : Model) : ¬ m.hi 95 → m.v 15 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm170 m, perm173 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 1 7 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c120 (m : Model) : ¬ m.hi 95 → m.v 11 ≤ m.v 95 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm130 m, perm137 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c122 (m : Model) : ¬ m.hi 95 → m.v 15 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm071 m, perm073 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord (by decide : (1 : Fin 8) < 3))
  · exact m.nu 0 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c123 (m : Model) : m.hi 95 → m.v 31 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm037 m, perm031 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c124 (m : Model) : ¬ m.hi 95 → m.v 11 ≤ m.v 31 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm031 m, perm037 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 0 3 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c125 (m : Model) : m.hi 95 → m.v 15 ≤ m.v 11 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm017 m, perm013 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c126 (m : Model) : ¬ m.hi 95 → m.v 11 ≤ m.v 15 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  rw [perm013 m, perm017 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 0 1 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
