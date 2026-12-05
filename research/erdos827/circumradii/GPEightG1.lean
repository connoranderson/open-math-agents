import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c216 (m : Model) : m.q 93 < 1 → m.v 11 ≤ m.v 29 → False := by
  intro h alt
  rw [perm031 m, perm035 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c220 (m : Model) : m.q 93 < 1 → m.v 11 ≤ m.v 13 → False := by
  intro h alt
  rw [perm013 m, perm015 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c223 (m : Model) : ¬ 1 < m.q 94 → ¬ m.q 94 < 1 → ¬ m.q 94 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c226 (m : Model) : m.q 94 < 1 → m.q 94 = 1 → False := by
  intro h g
  exact h.ne g

theorem c227 (m : Model) : ¬ m.q 94 < 1 → ¬ 1 < m.q 158 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c228 (m : Model) : 1 < m.q 94 → ¬ 1 < m.q 158 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6))

theorem c229 (m : Model) : ¬ m.q 94 < 1 → ¬ 1 < m.q 102 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c230 (m : Model) : 1 < m.q 94 → ¬ 1 < m.q 102 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c231 (m : Model) : ¬ m.q 94 < 1 → ¬ 1 < m.q 95 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c232 (m : Model) : 1 < m.q 94 → ¬ 1 < m.q 95 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 7))

theorem c234 (m : Model) : m.q 94 < 1 → m.v 30 ≤ m.v 94 → False := by
  intro h alt
  rw [perm360 m, perm361 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c238 (m : Model) : m.q 94 < 1 → m.v 14 ≤ m.v 94 → False := by
  intro h alt
  rw [perm160 m, perm163 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c241 (m : Model) : 1 < m.q 94 → m.v 94 ≤ m.v 11 → False := by
  intro h alt
  rw [perm136 m, perm130 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c242 (m : Model) : m.q 94 < 1 → m.v 11 ≤ m.v 94 → False := by
  intro h alt
  rw [perm130 m, perm136 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c243 (m : Model) : m.q 94 = 1 → ¬ m.v 11 ≤ m.v 94 → False := by
  intro h alt
  rw [perm130 m, perm136 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c246 (m : Model) : m.q 94 < 1 → m.v 14 ≤ m.v 30 → False := by
  intro h alt
  rw [perm061 m, perm063 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c249 (m : Model) : 1 < m.q 94 → m.v 30 ≤ m.v 11 → False := by
  intro h alt
  rw [perm036 m, perm031 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c250 (m : Model) : m.q 94 < 1 → m.v 11 ≤ m.v 30 → False := by
  intro h alt
  rw [perm031 m, perm036 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c251 (m : Model) : m.q 94 = 1 → ¬ m.v 11 ≤ m.v 30 → False := by
  intro h alt
  rw [perm031 m, perm036 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c254 (m : Model) : m.q 94 < 1 → m.v 11 ≤ m.v 14 → False := by
  intro h alt
  rw [perm013 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c257 (m : Model) : ¬ 1 < m.q 95 → ¬ m.q 95 < 1 → ¬ m.q 95 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c259 (m : Model) : 1 < m.q 95 → m.q 95 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c260 (m : Model) : m.q 95 < 1 → m.q 95 = 1 → False := by
  intro h g
  exact h.ne g

theorem c261 (m : Model) : ¬ m.q 95 < 1 → ¬ 1 < m.q 159 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c262 (m : Model) : 1 < m.q 95 → ¬ 1 < m.q 159 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (7 : Fin 8) ≤ 7))

theorem c263 (m : Model) : ¬ m.q 95 < 1 → ¬ 1 < m.q 103 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c264 (m : Model) : 1 < m.q 95 → ¬ 1 < m.q 103 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c265 (m : Model) : 1 < m.q 95 → m.v 95 ≤ m.v 31 → False := by
  intro h alt
  rw [perm371 m, perm370 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c266 (m : Model) : m.q 95 < 1 → m.v 31 ≤ m.v 95 → False := by
  intro h alt
  rw [perm370 m, perm371 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c270 (m : Model) : m.q 95 < 1 → m.v 15 ≤ m.v 95 → False := by
  intro h alt
  rw [perm170 m, perm173 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c271 (m : Model) : m.q 95 = 1 → ¬ m.v 15 ≤ m.v 95 → False := by
  intro h alt
  rw [perm170 m, perm173 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c273 (m : Model) : 1 < m.q 95 → m.v 95 ≤ m.v 11 → False := by
  intro h alt
  rw [perm137 m, perm130 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c274 (m : Model) : m.q 95 < 1 → m.v 11 ≤ m.v 95 → False := by
  intro h alt
  rw [perm130 m, perm137 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c275 (m : Model) : m.q 95 = 1 → ¬ m.v 11 ≤ m.v 95 → False := by
  intro h alt
  rw [perm130 m, perm137 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c278 (m : Model) : m.q 95 < 1 → m.v 15 ≤ m.v 31 → False := by
  intro h alt
  rw [perm071 m, perm073 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c280 (m : Model) : m.q 95 = 1 → ¬ m.v 31 ≤ m.v 15 → False := by
  intro h alt
  rw [perm073 m, perm071 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c281 (m : Model) : 1 < m.q 95 → m.v 31 ≤ m.v 11 → False := by
  intro h alt
  rw [perm037 m, perm031 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c282 (m : Model) : m.q 95 < 1 → m.v 11 ≤ m.v 31 → False := by
  intro h alt
  rw [perm031 m, perm037 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c283 (m : Model) : m.q 95 = 1 → ¬ m.v 11 ≤ m.v 31 → False := by
  intro h alt
  rw [perm031 m, perm037 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c286 (m : Model) : m.q 95 < 1 → m.v 11 ≤ m.v 15 → False := by
  intro h alt
  rw [perm013 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c287 (m : Model) : m.q 95 = 1 → ¬ m.v 11 ≤ m.v 15 → False := by
  intro h alt
  rw [perm013 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c292 (m : Model) : m.q 101 < 1 → m.q 101 = 1 → False := by
  intro h g
  exact h.ne g

theorem c293 (m : Model) : ¬ m.q 101 < 1 → ¬ 1 < m.q 165 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c294 (m : Model) : 1 < m.q 101 → ¬ 1 < m.q 165 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c295 (m : Model) : ¬ m.q 101 < 1 → ¬ 1 < m.q 102 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c298 (m : Model) : m.q 101 < 1 → m.v 37 ≤ m.v 101 → False := by
  intro h alt
  rw [perm450 m, perm451 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c302 (m : Model) : m.q 101 < 1 → m.v 13 ≤ m.v 101 → False := by
  intro h alt
  rw [perm150 m, perm154 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c306 (m : Model) : m.q 101 < 1 → m.v 12 ≤ m.v 101 → False := by
  intro h alt
  rw [perm140 m, perm145 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c307 (m : Model) : m.q 101 = 1 → ¬ m.v 12 ≤ m.v 101 → False := by
  intro h alt
  rw [perm140 m, perm145 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c310 (m : Model) : m.q 101 < 1 → m.v 13 ≤ m.v 37 → False := by
  intro h alt
  rw [perm051 m, perm054 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c314 (m : Model) : m.q 101 < 1 → m.v 12 ≤ m.v 37 → False := by
  intro h alt
  rw [perm041 m, perm045 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c318 (m : Model) : m.q 101 < 1 → m.v 12 ≤ m.v 13 → False := by
  intro h alt
  rw [perm014 m, perm015 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c321 (m : Model) : ¬ 1 < m.q 102 → ¬ m.q 102 < 1 → ¬ m.q 102 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c324 (m : Model) : m.q 102 < 1 → m.q 102 = 1 → False := by
  intro h g
  exact h.ne g

theorem c325 (m : Model) : ¬ m.q 102 < 1 → ¬ 1 < m.q 166 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c326 (m : Model) : 1 < m.q 102 → ¬ 1 < m.q 166 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c327 (m : Model) : ¬ m.q 102 < 1 → ¬ 1 < m.q 110 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c328 (m : Model) : 1 < m.q 102 → ¬ 1 < m.q 110 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c329 (m : Model) : ¬ m.q 102 < 1 → ¬ 1 < m.q 103 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c330 (m : Model) : 1 < m.q 102 → ¬ 1 < m.q 103 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c332 (m : Model) : m.q 102 < 1 → m.v 38 ≤ m.v 102 → False := by
  intro h alt
  rw [perm460 m, perm461 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c333 (m : Model) : m.q 102 = 1 → ¬ m.v 38 ≤ m.v 102 → False := by
  intro h alt
  rw [perm460 m, perm461 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c336 (m : Model) : m.q 102 < 1 → m.v 14 ≤ m.v 102 → False := by
  intro h alt
  rw [perm160 m, perm164 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c340 (m : Model) : m.q 102 < 1 → m.v 12 ≤ m.v 102 → False := by
  intro h alt
  rw [perm140 m, perm146 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c341 (m : Model) : m.q 102 = 1 → ¬ m.v 12 ≤ m.v 102 → False := by
  intro h alt
  rw [perm140 m, perm146 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c344 (m : Model) : m.q 102 < 1 → m.v 14 ≤ m.v 38 → False := by
  intro h alt
  rw [perm061 m, perm064 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c345 (m : Model) : m.q 102 = 1 → ¬ m.v 14 ≤ m.v 38 → False := by
  intro h alt
  rw [perm061 m, perm064 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c347 (m : Model) : 1 < m.q 102 → m.v 38 ≤ m.v 12 → False := by
  intro h alt
  rw [perm046 m, perm041 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c348 (m : Model) : m.q 102 < 1 → m.v 12 ≤ m.v 38 → False := by
  intro h alt
  rw [perm041 m, perm046 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c349 (m : Model) : m.q 102 = 1 → ¬ m.v 12 ≤ m.v 38 → False := by
  intro h alt
  rw [perm041 m, perm046 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge


end RectangularCircumradii.Signed.GPEight
