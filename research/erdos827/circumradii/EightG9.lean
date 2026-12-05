import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c792 (m : Model) : m.hi 1253 → m.v 157 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm235 m, perm234 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c793 (m : Model) : ¬ m.hi 1253 → m.v 156 ≤ m.v 157 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  rw [perm234 m, perm235 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 2 3 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c794 (m : Model) : m.hi 1254 → ¬ m.hi 1262 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c795 (m : Model) : m.hi 1254 → ¬ m.hi 1255 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c796 (m : Model) : m.hi 1254 → m.v 230 ≤ m.v 166 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm463 m, perm462 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c797 (m : Model) : ¬ m.hi 1254 → m.v 166 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm462 m, perm463 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 4 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c798 (m : Model) : m.hi 1254 → m.v 230 ≤ m.v 158 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm364 m, perm362 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c799 (m : Model) : ¬ m.hi 1254 → m.v 158 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm362 m, perm364 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 3 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c800 (m : Model) : m.hi 1254 → m.v 230 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm346 m, perm342 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c801 (m : Model) : ¬ m.hi 1254 → m.v 156 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm342 m, perm346 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 3 4 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c802 (m : Model) : m.hi 1254 → m.v 166 ≤ m.v 158 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm264 m, perm263 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c803 (m : Model) : ¬ m.hi 1254 → m.v 158 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm263 m, perm264 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 2 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c804 (m : Model) : m.hi 1254 → m.v 166 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm246 m, perm243 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c805 (m : Model) : ¬ m.hi 1254 → m.v 156 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm243 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 2 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c806 (m : Model) : m.hi 1254 → m.v 158 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm236 m, perm234 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c807 (m : Model) : ¬ m.hi 1254 → m.v 156 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  rw [perm234 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 2 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c808 (m : Model) : m.hi 1255 → ¬ m.hi 1263 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c809 (m : Model) : m.hi 1255 → m.v 231 ≤ m.v 167 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm473 m, perm472 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c810 (m : Model) : ¬ m.hi 1255 → m.v 167 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm472 m, perm473 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 4 7 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c811 (m : Model) : m.hi 1255 → m.v 231 ≤ m.v 159 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm374 m, perm372 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c812 (m : Model) : ¬ m.hi 1255 → m.v 159 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm372 m, perm374 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 3 7 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c813 (m : Model) : m.hi 1255 → m.v 231 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm347 m, perm342 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c814 (m : Model) : ¬ m.hi 1255 → m.v 156 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm342 m, perm347 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 3 4 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c815 (m : Model) : m.hi 1255 → m.v 167 ≤ m.v 159 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm274 m, perm273 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c816 (m : Model) : ¬ m.hi 1255 → m.v 159 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm273 m, perm274 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 2 7 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c817 (m : Model) : m.hi 1255 → m.v 167 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm247 m, perm243 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c818 (m : Model) : ¬ m.hi 1255 → m.v 156 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm243 m, perm247 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 2 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c819 (m : Model) : m.hi 1255 → m.v 159 ≤ m.v 156 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm237 m, perm234 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c820 (m : Model) : ¬ m.hi 1255 → m.v 156 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  rw [perm234 m, perm237 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 2 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c821 (m : Model) : m.hi 1262 → ¬ m.hi 1326 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c822 (m : Model) : m.hi 1262 → ¬ m.hi 1263 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c823 (m : Model) : m.hi 1262 → m.v 238 ≤ m.v 174 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm562 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c824 (m : Model) : ¬ m.hi 1262 → m.v 174 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm562 m, perm563 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 5 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c825 (m : Model) : m.hi 1262 → m.v 238 ≤ m.v 158 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm362 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c826 (m : Model) : ¬ m.hi 1262 → m.v 158 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm362 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 3 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c828 (m : Model) : ¬ m.hi 1262 → m.v 157 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm352 m, perm356 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · exact m.nu 3 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c829 (m : Model) : m.hi 1262 → m.v 174 ≤ m.v 158 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm263 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c830 (m : Model) : ¬ m.hi 1262 → m.v 158 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm263 m, perm265 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 2 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c831 (m : Model) : m.hi 1262 → m.v 174 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm253 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c832 (m : Model) : ¬ m.hi 1262 → m.v 157 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm253 m, perm256 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 2 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c833 (m : Model) : m.hi 1262 → m.v 158 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm236 m, perm235 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c834 (m : Model) : ¬ m.hi 1262 → m.v 157 ≤ m.v 158 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  rw [perm235 m, perm236 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 2 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c835 (m : Model) : m.hi 1263 → ¬ m.hi 1327 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c836 (m : Model) : m.hi 1263 → ¬ m.hi 1271 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c837 (m : Model) : m.hi 1263 → m.v 239 ≤ m.v 175 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm573 m, perm572 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c838 (m : Model) : ¬ m.hi 1263 → m.v 175 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm572 m, perm573 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 5 7 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c839 (m : Model) : m.hi 1263 → m.v 239 ≤ m.v 159 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm375 m, perm372 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c840 (m : Model) : ¬ m.hi 1263 → m.v 159 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm372 m, perm375 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 3 7 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c841 (m : Model) : m.hi 1263 → m.v 239 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm357 m, perm352 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c842 (m : Model) : ¬ m.hi 1263 → m.v 157 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm352 m, perm357 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 3 5 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c843 (m : Model) : m.hi 1263 → m.v 175 ≤ m.v 159 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm275 m, perm273 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c844 (m : Model) : ¬ m.hi 1263 → m.v 159 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm273 m, perm275 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 2 7 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c845 (m : Model) : m.hi 1263 → m.v 175 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm257 m, perm253 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c846 (m : Model) : ¬ m.hi 1263 → m.v 157 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm253 m, perm257 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 2 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c847 (m : Model) : m.hi 1263 → m.v 159 ≤ m.v 157 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm237 m, perm235 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c848 (m : Model) : ¬ m.hi 1263 → m.v 157 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  rw [perm235 m, perm237 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 2 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c849 (m : Model) : m.hi 1271 → ¬ m.hi 1335 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c850 (m : Model) : m.hi 1271 → m.v 247 ≤ m.v 183 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm673 m, perm672 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c851 (m : Model) : ¬ m.hi 1271 → m.v 183 ≤ m.v 247 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm672 m, perm673 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord (by decide : (2 : Fin 8) < 3))
  · exact m.nu 6 7 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c852 (m : Model) : m.hi 1271 → m.v 247 ≤ m.v 159 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm376 m, perm372 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c856 (m : Model) : m.hi 1271 → m.v 183 ≤ m.v 159 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm276 m, perm273 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c857 (m : Model) : ¬ m.hi 1271 → m.v 159 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm273 m, perm276 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · exact m.nu 2 7 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c858 (m : Model) : m.hi 1271 → m.v 183 ≤ m.v 158 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm267 m, perm263 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c859 (m : Model) : ¬ m.hi 1271 → m.v 158 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm263 m, perm267 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · exact m.nu 2 6 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c860 (m : Model) : m.hi 1271 → m.v 159 ≤ m.v 158 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm237 m, perm236 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c861 (m : Model) : ¬ m.hi 1271 → m.v 158 ≤ m.v 159 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  rw [perm236 m, perm237 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 2 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c862 (m : Model) : m.hi 1326 → ¬ m.hi 1838 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c863 (m : Model) : m.hi 1326 → ¬ m.hi 1327 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c864 (m : Model) : m.hi 1326 → m.v 302 ≤ m.v 174 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm562 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c866 (m : Model) : m.hi 1326 → m.v 302 ≤ m.v 166 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm462 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
