import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c127 (m : Model) : m.hi 101 → ¬ m.hi 165 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c128 (m : Model) : m.hi 101 → ¬ m.hi 102 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c129 (m : Model) : m.hi 101 → m.v 101 ≤ m.v 37 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm451 m, perm450 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c130 (m : Model) : ¬ m.hi 101 → m.v 37 ≤ m.v 101 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm450 m, perm451 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 4 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c132 (m : Model) : ¬ m.hi 101 → m.v 13 ≤ m.v 101 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm150 m, perm154 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 1 5 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c136 (m : Model) : ¬ m.hi 101 → m.v 13 ≤ m.v 37 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm051 m, perm054 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 0 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c138 (m : Model) : ¬ m.hi 101 → m.v 12 ≤ m.v 37 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm041 m, perm045 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 0 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c140 (m : Model) : ¬ m.hi 101 → m.v 12 ≤ m.v 13 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at h
  rw [perm014 m, perm015 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 0 1 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c142 (m : Model) : m.hi 102 → ¬ m.hi 110 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c143 (m : Model) : m.hi 102 → ¬ m.hi 103 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c144 (m : Model) : m.hi 102 → m.v 102 ≤ m.v 38 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm461 m, perm460 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c145 (m : Model) : ¬ m.hi 102 → m.v 38 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm460 m, perm461 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 4 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c147 (m : Model) : ¬ m.hi 102 → m.v 14 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm160 m, perm164 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 1 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c149 (m : Model) : ¬ m.hi 102 → m.v 12 ≤ m.v 102 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm140 m, perm146 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 1 4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c151 (m : Model) : ¬ m.hi 102 → m.v 14 ≤ m.v 38 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm061 m, perm064 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 0 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c155 (m : Model) : ¬ m.hi 102 → m.v 12 ≤ m.v 14 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  rw [perm014 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 0 1 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c156 (m : Model) : m.hi 103 → ¬ m.hi 167 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c157 (m : Model) : m.hi 103 → ¬ m.hi 111 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c158 (m : Model) : m.hi 103 → m.v 103 ≤ m.v 39 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm471 m, perm470 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c159 (m : Model) : ¬ m.hi 103 → m.v 39 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm470 m, perm471 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 4 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c161 (m : Model) : ¬ m.hi 103 → m.v 15 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm170 m, perm174 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 4) (m.ord (by decide : (0 : Fin 8) < 4))
  · exact m.nu 1 7 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c163 (m : Model) : ¬ m.hi 103 → m.v 12 ≤ m.v 103 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm140 m, perm147 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 1 4 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c164 (m : Model) : m.hi 103 → m.v 39 ≤ m.v 15 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm074 m, perm071 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c165 (m : Model) : ¬ m.hi 103 → m.v 15 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm071 m, perm074 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord (by decide : (1 : Fin 8) < 4))
  · exact m.nu 0 7 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c166 (m : Model) : m.hi 103 → m.v 39 ≤ m.v 12 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm047 m, perm041 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c167 (m : Model) : ¬ m.hi 103 → m.v 12 ≤ m.v 39 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm041 m, perm047 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 0 4 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c169 (m : Model) : ¬ m.hi 103 → m.v 12 ≤ m.v 15 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  rw [perm014 m, perm017 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 0 1 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c170 (m : Model) : m.hi 110 → ¬ m.hi 174 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c171 (m : Model) : m.hi 110 → ¬ m.hi 111 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c173 (m : Model) : ¬ m.hi 110 → m.v 46 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm560 m, perm561 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 5 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c175 (m : Model) : ¬ m.hi 110 → m.v 14 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm160 m, perm165 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 1 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c177 (m : Model) : ¬ m.hi 110 → m.v 13 ≤ m.v 110 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm150 m, perm156 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 1 5 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c179 (m : Model) : ¬ m.hi 110 → m.v 14 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm061 m, perm065 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 0 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c181 (m : Model) : ¬ m.hi 110 → m.v 13 ≤ m.v 46 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm051 m, perm056 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 0 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c183 (m : Model) : ¬ m.hi 110 → m.v 13 ≤ m.v 14 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  rw [perm015 m, perm016 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 0 1 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c184 (m : Model) : m.hi 111 → ¬ m.hi 175 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c185 (m : Model) : m.hi 111 → ¬ m.hi 119 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c186 (m : Model) : m.hi 111 → m.v 111 ≤ m.v 47 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm571 m, perm570 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c187 (m : Model) : ¬ m.hi 111 → m.v 47 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm570 m, perm571 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 5 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c188 (m : Model) : m.hi 111 → m.v 111 ≤ m.v 15 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm175 m, perm170 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c189 (m : Model) : ¬ m.hi 111 → m.v 15 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm170 m, perm175 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 5) (m.ord (by decide : (0 : Fin 8) < 5))
  · exact m.nu 1 7 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c190 (m : Model) : m.hi 111 → m.v 111 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm157 m, perm150 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c191 (m : Model) : ¬ m.hi 111 → m.v 13 ≤ m.v 111 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm150 m, perm157 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 1 5 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c192 (m : Model) : m.hi 111 → m.v 47 ≤ m.v 15 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm075 m, perm071 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c193 (m : Model) : ¬ m.hi 111 → m.v 15 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm071 m, perm075 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord (by decide : (1 : Fin 8) < 5))
  · exact m.nu 0 7 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c194 (m : Model) : m.hi 111 → m.v 47 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm057 m, perm051 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c195 (m : Model) : ¬ m.hi 111 → m.v 13 ≤ m.v 47 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm051 m, perm057 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 0 5 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c196 (m : Model) : m.hi 111 → m.v 15 ≤ m.v 13 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm017 m, perm015 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c197 (m : Model) : ¬ m.hi 111 → m.v 13 ≤ m.v 15 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  rw [perm015 m, perm017 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 0 1 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c198 (m : Model) : m.hi 119 → ¬ m.hi 183 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c199 (m : Model) : m.hi 119 → m.v 119 ≤ m.v 55 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm671 m, perm670 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c200 (m : Model) : ¬ m.hi 119 → m.v 55 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm670 m, perm671 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 1) (m.ord (by decide : (0 : Fin 8) < 1))
  · exact m.nu 6 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c201 (m : Model) : m.hi 119 → m.v 119 ≤ m.v 15 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm176 m, perm170 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c202 (m : Model) : ¬ m.hi 119 → m.v 15 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm170 m, perm176 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 6) (m.ord (by decide : (0 : Fin 8) < 6))
  · exact m.nu 1 7 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c203 (m : Model) : m.hi 119 → m.v 119 ≤ m.v 14 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm167 m, perm160 m] at alt
  apply strict_shared_pos (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c204 (m : Model) : ¬ m.hi 119 → m.v 14 ≤ m.v 119 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm160 m, perm167 m] at alt
  apply strict_shared_neg (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) (m.ord (by decide : (0 : Fin 8) < 7))
  · exact m.nu 1 6 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c205 (m : Model) : m.hi 119 → m.v 55 ≤ m.v 15 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm076 m, perm071 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c206 (m : Model) : ¬ m.hi 119 → m.v 15 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm071 m, perm076 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord (by decide : (1 : Fin 8) < 6))
  · exact m.nu 0 7 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c207 (m : Model) : m.hi 119 → m.v 55 ≤ m.v 14 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm067 m, perm061 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c208 (m : Model) : ¬ m.hi 119 → m.v 14 ≤ m.v 55 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm061 m, perm067 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 7) (m.ord (by decide : (1 : Fin 8) < 7))
  · exact m.nu 0 6 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c209 (m : Model) : m.hi 119 → m.v 15 ≤ m.v 14 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm017 m, perm016 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c210 (m : Model) : ¬ m.hi 119 → m.v 14 ≤ m.v 15 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  rw [perm016 m, perm017 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 0 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c211 (m : Model) : m.hi 156 → ¬ m.hi 668 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4))

theorem c212 (m : Model) : m.hi 156 → ¬ m.hi 157 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5))

theorem c214 (m : Model) : ¬ m.hi 156 → m.v 28 ≤ m.v 156 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm340 m, perm342 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.ord (by decide : (0 : Fin 8) < 2))
  · exact m.nu 3 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c216 (m : Model) : ¬ m.hi 156 → m.v 20 ≤ m.v 156 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm240 m, perm243 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.ord (by decide : (0 : Fin 8) < 3))
  · exact m.nu 2 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c219 (m : Model) : m.hi 156 → m.v 28 ≤ m.v 20 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm043 m, perm042 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c220 (m : Model) : ¬ m.hi 156 → m.v 20 ≤ m.v 28 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm042 m, perm043 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 0 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c221 (m : Model) : m.hi 156 → m.v 28 ≤ m.v 19 → False := by
  intro h alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm034 m, perm032 m] at alt
  apply strict_shared_pos (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c222 (m : Model) : ¬ m.hi 156 → m.v 19 ≤ m.v 28 → False := by
  intro h alt
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at h
  rw [perm032 m, perm034 m] at alt
  apply strict_shared_neg (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
