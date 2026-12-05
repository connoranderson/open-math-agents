import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c3121 (m : Model) : 1 < m.q 1752 → m.v 294 ≤ m.v 213 → False := by
  intro h alt
  rw [perm563 m, perm562 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3122 (m : Model) : m.q 1752 < 1 → m.v 213 ≤ m.v 294 → False := by
  intro h alt
  rw [perm562 m, perm563 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3125 (m : Model) : 1 < m.q 1752 → m.v 294 ≤ m.v 195 → False := by
  intro h alt
  rw [perm365 m, perm362 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3126 (m : Model) : m.q 1752 < 1 → m.v 195 ≤ m.v 294 → False := by
  intro h alt
  rw [perm362 m, perm365 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3129 (m : Model) : 1 < m.q 1752 → m.v 294 ≤ m.v 194 → False := by
  intro h alt
  rw [perm356 m, perm352 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3130 (m : Model) : m.q 1752 < 1 → m.v 194 ≤ m.v 294 → False := by
  intro h alt
  rw [perm352 m, perm356 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3131 (m : Model) : m.q 1752 = 1 → ¬ m.v 194 ≤ m.v 294 → False := by
  intro h alt
  rw [perm352 m, perm356 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3133 (m : Model) : 1 < m.q 1752 → m.v 213 ≤ m.v 195 → False := by
  intro h alt
  rw [perm265 m, perm263 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3134 (m : Model) : m.q 1752 < 1 → m.v 195 ≤ m.v 213 → False := by
  intro h alt
  rw [perm263 m, perm265 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3137 (m : Model) : 1 < m.q 1752 → m.v 213 ≤ m.v 194 → False := by
  intro h alt
  rw [perm256 m, perm253 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3138 (m : Model) : m.q 1752 < 1 → m.v 194 ≤ m.v 213 → False := by
  intro h alt
  rw [perm253 m, perm256 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3139 (m : Model) : m.q 1752 = 1 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro h alt
  rw [perm253 m, perm256 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3141 (m : Model) : 1 < m.q 1752 → m.v 195 ≤ m.v 194 → False := by
  intro h alt
  rw [perm236 m, perm235 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3142 (m : Model) : m.q 1752 < 1 → m.v 194 ≤ m.v 195 → False := by
  intro h alt
  rw [perm235 m, perm236 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3143 (m : Model) : m.q 1752 = 1 → ¬ m.v 194 ≤ m.v 195 → False := by
  intro h alt
  rw [perm235 m, perm236 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3147 (m : Model) : 1 < m.q 1753 → m.q 1753 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3149 (m : Model) : ¬ m.q 1753 < 1 → ¬ 1 < m.q 1834 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3152 (m : Model) : 1 < m.q 1753 → ¬ 1 < m.q 1762 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c3154 (m : Model) : 1 < m.q 1753 → ¬ 1 < m.q 1754 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c3159 (m : Model) : 1 < m.q 1753 → m.v 295 ≤ m.v 196 → False := by
  intro h alt
  rw [perm375 m, perm372 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3164 (m : Model) : m.q 1753 < 1 → m.v 194 ≤ m.v 295 → False := by
  intro h alt
  rw [perm352 m, perm357 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3181 (m : Model) : 1 < m.q 1754 → m.q 1754 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3186 (m : Model) : 1 < m.q 1754 → ¬ 1 < m.q 1763 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c3187 (m : Model) : 1 < m.q 1754 → m.v 296 ≤ m.v 215 → False := by
  intro h alt
  rw [perm583 m, perm582 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3191 (m : Model) : 1 < m.q 1754 → m.v 296 ≤ m.v 197 → False := by
  intro h alt
  rw [perm385 m, perm382 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3195 (m : Model) : 1 < m.q 1754 → m.v 296 ≤ m.v 194 → False := by
  intro h alt
  rw [perm358 m, perm352 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3198 (m : Model) : m.q 1754 = 1 → ¬ m.v 296 ≤ m.v 194 → False := by
  intro h alt
  rw [perm358 m, perm352 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3199 (m : Model) : 1 < m.q 1754 → m.v 215 ≤ m.v 197 → False := by
  intro h alt
  rw [perm285 m, perm283 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 8) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3201 (m : Model) : m.q 1754 = 1 → ¬ m.v 197 ≤ m.v 215 → False := by
  intro h alt
  rw [perm283 m, perm285 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 8) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3203 (m : Model) : 1 < m.q 1754 → m.v 215 ≤ m.v 194 → False := by
  intro h alt
  rw [perm258 m, perm253 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3207 (m : Model) : 1 < m.q 1754 → m.v 197 ≤ m.v 194 → False := by
  intro h alt
  rw [perm238 m, perm235 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3218 (m : Model) : 1 < m.q 1762 → ¬ 1 < m.q 1763 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c3243 (m : Model) : ¬ 1 < m.q 1763 → ¬ m.q 1763 < 1 → ¬ m.q 1763 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3245 (m : Model) : 1 < m.q 1763 → m.q 1763 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3250 (m : Model) : 1 < m.q 1763 → ¬ 1 < m.q 1772 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3251 (m : Model) : 1 < m.q 1763 → m.v 305 ≤ m.v 224 → False := by
  intro h alt
  rw [perm683 m, perm682 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3259 (m : Model) : 1 < m.q 1763 → m.v 305 ≤ m.v 195 → False := by
  intro h alt
  rw [perm368 m, perm362 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 8) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3262 (m : Model) : m.q 1763 = 1 → ¬ m.v 305 ≤ m.v 195 → False := by
  intro h alt
  rw [perm368 m, perm362 m] at alt
  change m.x 2 * m.x 3 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3268 (m : Model) : m.q 1763 < 1 → m.v 195 ≤ m.v 224 → False := by
  intro h alt
  rw [perm263 m, perm268 m] at alt
  change m.x 2 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3270 (m : Model) : m.q 1763 = 1 → ¬ m.v 224 ≤ m.v 195 → False := by
  intro h alt
  rw [perm268 m, perm263 m] at alt
  change m.x 2 * m.x 3 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3271 (m : Model) : 1 < m.q 1763 → m.v 197 ≤ m.v 195 → False := by
  intro h alt
  rw [perm238 m, perm236 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3301 (m : Model) : 1 < m.q 1772 → m.v 197 ≤ m.v 196 → False := by
  intro h alt
  rw [perm238 m, perm237 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3305 (m : Model) : ¬ 1 < m.q 1833 → ¬ m.q 1833 < 1 → ¬ m.q 1833 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3307 (m : Model) : 1 < m.q 1833 → m.q 1833 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3308 (m : Model) : m.q 1833 < 1 → m.q 1833 = 1 → False := by
  intro h g
  exact h.ne g

theorem c3309 (m : Model) : ¬ m.q 1833 < 1 → ¬ 1 < m.q 2562 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3310 (m : Model) : 1 < m.q 1833 → ¬ 1 < m.q 2562 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c3313 (m : Model) : 1 < m.q 1833 → m.v 375 ≤ m.v 213 → False := by
  intro h alt
  rw [perm564 m, perm562 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3314 (m : Model) : m.q 1833 < 1 → m.v 213 ≤ m.v 375 → False := by
  intro h alt
  rw [perm562 m, perm564 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3315 (m : Model) : m.q 1833 = 1 → ¬ m.v 213 ≤ m.v 375 → False := by
  intro h alt
  rw [perm562 m, perm564 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3316 (m : Model) : m.q 1833 = 1 → ¬ m.v 375 ≤ m.v 213 → False := by
  intro h alt
  rw [perm564 m, perm562 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3317 (m : Model) : 1 < m.q 1833 → m.v 375 ≤ m.v 204 → False := by
  intro h alt
  rw [perm465 m, perm462 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3318 (m : Model) : m.q 1833 < 1 → m.v 204 ≤ m.v 375 → False := by
  intro h alt
  rw [perm462 m, perm465 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3319 (m : Model) : m.q 1833 = 1 → ¬ m.v 204 ≤ m.v 375 → False := by
  intro h alt
  rw [perm462 m, perm465 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3320 (m : Model) : m.q 1833 = 1 → ¬ m.v 375 ≤ m.v 204 → False := by
  intro h alt
  rw [perm465 m, perm462 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3321 (m : Model) : 1 < m.q 1833 → m.v 375 ≤ m.v 203 → False := by
  intro h alt
  rw [perm456 m, perm452 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3322 (m : Model) : m.q 1833 < 1 → m.v 203 ≤ m.v 375 → False := by
  intro h alt
  rw [perm452 m, perm456 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3323 (m : Model) : m.q 1833 = 1 → ¬ m.v 203 ≤ m.v 375 → False := by
  intro h alt
  rw [perm452 m, perm456 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3324 (m : Model) : m.q 1833 = 1 → ¬ m.v 375 ≤ m.v 203 → False := by
  intro h alt
  rw [perm456 m, perm452 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3325 (m : Model) : 1 < m.q 1833 → m.v 213 ≤ m.v 204 → False := by
  intro h alt
  rw [perm265 m, perm264 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3326 (m : Model) : m.q 1833 < 1 → m.v 204 ≤ m.v 213 → False := by
  intro h alt
  rw [perm264 m, perm265 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3329 (m : Model) : 1 < m.q 1833 → m.v 213 ≤ m.v 203 → False := by
  intro h alt
  rw [perm256 m, perm254 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3331 (m : Model) : m.q 1833 = 1 → ¬ m.v 203 ≤ m.v 213 → False := by
  intro h alt
  rw [perm254 m, perm256 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3333 (m : Model) : 1 < m.q 1833 → m.v 204 ≤ m.v 203 → False := by
  intro h alt
  rw [perm246 m, perm245 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3335 (m : Model) : m.q 1833 = 1 → ¬ m.v 203 ≤ m.v 204 → False := by
  intro h alt
  rw [perm245 m, perm246 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3339 (m : Model) : 1 < m.q 1834 → m.q 1834 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3344 (m : Model) : 1 < m.q 1834 → ¬ 1 < m.q 1843 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c3346 (m : Model) : 1 < m.q 1834 → ¬ 1 < m.q 1835 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c3347 (m : Model) : 1 < m.q 1834 → m.v 376 ≤ m.v 214 → False := by
  intro h alt
  rw [perm574 m, perm572 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3351 (m : Model) : 1 < m.q 1834 → m.v 376 ≤ m.v 205 → False := by
  intro h alt
  rw [perm475 m, perm472 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
