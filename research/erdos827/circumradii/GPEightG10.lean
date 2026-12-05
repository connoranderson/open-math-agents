import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1180 (m : Model) : m.q 669 < 1 → m.v 93 ≤ m.v 157 → False := by
  intro h alt
  rw [perm351 m, perm352 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1183 (m : Model) : 1 < m.q 669 → m.v 157 ≤ m.v 85 → False := by
  intro h alt
  rw [perm253 m, perm251 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1184 (m : Model) : m.q 669 < 1 → m.v 85 ≤ m.v 157 → False := by
  intro h alt
  rw [perm251 m, perm253 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1185 (m : Model) : m.q 669 = 1 → ¬ m.v 85 ≤ m.v 157 → False := by
  intro h alt
  rw [perm251 m, perm253 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1188 (m : Model) : m.q 669 < 1 → m.v 83 ≤ m.v 157 → False := by
  intro h alt
  rw [perm231 m, perm235 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1192 (m : Model) : m.q 669 < 1 → m.v 85 ≤ m.v 93 → False := by
  intro h alt
  rw [perm152 m, perm153 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1195 (m : Model) : 1 < m.q 669 → m.v 93 ≤ m.v 83 → False := by
  intro h alt
  rw [perm135 m, perm132 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1196 (m : Model) : m.q 669 < 1 → m.v 83 ≤ m.v 93 → False := by
  intro h alt
  rw [perm132 m, perm135 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1197 (m : Model) : m.q 669 = 1 → ¬ m.v 83 ≤ m.v 93 → False := by
  intro h alt
  rw [perm132 m, perm135 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1200 (m : Model) : m.q 669 < 1 → m.v 83 ≤ m.v 85 → False := by
  intro h alt
  rw [perm123 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1203 (m : Model) : ¬ 1 < m.q 670 → ¬ m.q 670 < 1 → ¬ m.q 670 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1206 (m : Model) : m.q 670 < 1 → m.q 670 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1207 (m : Model) : ¬ m.q 670 < 1 → ¬ 1 < m.q 678 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1208 (m : Model) : 1 < m.q 670 → ¬ 1 < m.q 678 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c1209 (m : Model) : ¬ m.q 670 < 1 → ¬ 1 < m.q 671 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1210 (m : Model) : 1 < m.q 670 → ¬ 1 < m.q 671 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 7))

theorem c1212 (m : Model) : m.q 670 < 1 → m.v 94 ≤ m.v 158 → False := by
  intro h alt
  rw [perm361 m, perm362 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1216 (m : Model) : m.q 670 < 1 → m.v 86 ≤ m.v 158 → False := by
  intro h alt
  rw [perm261 m, perm263 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1219 (m : Model) : 1 < m.q 670 → m.v 158 ≤ m.v 83 → False := by
  intro h alt
  rw [perm236 m, perm231 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1220 (m : Model) : m.q 670 < 1 → m.v 83 ≤ m.v 158 → False := by
  intro h alt
  rw [perm231 m, perm236 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1221 (m : Model) : m.q 670 = 1 → ¬ m.v 83 ≤ m.v 158 → False := by
  intro h alt
  rw [perm231 m, perm236 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1224 (m : Model) : m.q 670 < 1 → m.v 86 ≤ m.v 94 → False := by
  intro h alt
  rw [perm162 m, perm163 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1227 (m : Model) : 1 < m.q 670 → m.v 94 ≤ m.v 83 → False := by
  intro h alt
  rw [perm136 m, perm132 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1228 (m : Model) : m.q 670 < 1 → m.v 83 ≤ m.v 94 → False := by
  intro h alt
  rw [perm132 m, perm136 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1229 (m : Model) : m.q 670 = 1 → ¬ m.v 83 ≤ m.v 94 → False := by
  intro h alt
  rw [perm132 m, perm136 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1232 (m : Model) : m.q 670 < 1 → m.v 83 ≤ m.v 86 → False := by
  intro h alt
  rw [perm123 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1235 (m : Model) : ¬ 1 < m.q 671 → ¬ m.q 671 < 1 → ¬ m.q 671 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1236 (m : Model) : 1 < m.q 671 → m.q 671 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c1238 (m : Model) : m.q 671 < 1 → m.q 671 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1239 (m : Model) : ¬ m.q 671 < 1 → ¬ 1 < m.q 679 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1240 (m : Model) : 1 < m.q 671 → ¬ 1 < m.q 679 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c1241 (m : Model) : 1 < m.q 671 → m.v 159 ≤ m.v 95 → False := by
  intro h alt
  rw [perm372 m, perm371 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1242 (m : Model) : m.q 671 < 1 → m.v 95 ≤ m.v 159 → False := by
  intro h alt
  rw [perm371 m, perm372 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1243 (m : Model) : m.q 671 = 1 → ¬ m.v 95 ≤ m.v 159 → False := by
  intro h alt
  rw [perm371 m, perm372 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1244 (m : Model) : m.q 671 = 1 → ¬ m.v 159 ≤ m.v 95 → False := by
  intro h alt
  rw [perm372 m, perm371 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1245 (m : Model) : 1 < m.q 671 → m.v 159 ≤ m.v 87 → False := by
  intro h alt
  rw [perm273 m, perm271 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1246 (m : Model) : m.q 671 < 1 → m.v 87 ≤ m.v 159 → False := by
  intro h alt
  rw [perm271 m, perm273 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1247 (m : Model) : m.q 671 = 1 → ¬ m.v 87 ≤ m.v 159 → False := by
  intro h alt
  rw [perm271 m, perm273 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1249 (m : Model) : 1 < m.q 671 → m.v 159 ≤ m.v 83 → False := by
  intro h alt
  rw [perm237 m, perm231 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1250 (m : Model) : m.q 671 < 1 → m.v 83 ≤ m.v 159 → False := by
  intro h alt
  rw [perm231 m, perm237 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1251 (m : Model) : m.q 671 = 1 → ¬ m.v 83 ≤ m.v 159 → False := by
  intro h alt
  rw [perm231 m, perm237 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1254 (m : Model) : m.q 671 < 1 → m.v 87 ≤ m.v 95 → False := by
  intro h alt
  rw [perm172 m, perm173 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1257 (m : Model) : 1 < m.q 671 → m.v 95 ≤ m.v 83 → False := by
  intro h alt
  rw [perm137 m, perm132 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1258 (m : Model) : m.q 671 < 1 → m.v 83 ≤ m.v 95 → False := by
  intro h alt
  rw [perm132 m, perm137 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1259 (m : Model) : m.q 671 = 1 → ¬ m.v 83 ≤ m.v 95 → False := by
  intro h alt
  rw [perm132 m, perm137 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1262 (m : Model) : m.q 671 < 1 → m.v 83 ≤ m.v 87 → False := by
  intro h alt
  rw [perm123 m, perm127 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1263 (m : Model) : m.q 671 = 1 → ¬ m.v 83 ≤ m.v 87 → False := by
  intro h alt
  rw [perm123 m, perm127 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1265 (m : Model) : ¬ 1 < m.q 677 → ¬ m.q 677 < 1 → ¬ m.q 677 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1267 (m : Model) : 1 < m.q 677 → m.q 677 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1268 (m : Model) : m.q 677 < 1 → m.q 677 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1269 (m : Model) : ¬ m.q 677 < 1 → ¬ 1 < m.q 741 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1270 (m : Model) : 1 < m.q 677 → ¬ 1 < m.q 741 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c1271 (m : Model) : ¬ m.q 677 < 1 → ¬ 1 < m.q 678 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1272 (m : Model) : 1 < m.q 677 → ¬ 1 < m.q 678 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c1273 (m : Model) : 1 < m.q 677 → m.v 165 ≤ m.v 101 → False := by
  intro h alt
  rw [perm452 m, perm451 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1274 (m : Model) : m.q 677 < 1 → m.v 101 ≤ m.v 165 → False := by
  intro h alt
  rw [perm451 m, perm452 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1278 (m : Model) : m.q 677 < 1 → m.v 85 ≤ m.v 165 → False := by
  intro h alt
  rw [perm251 m, perm254 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1279 (m : Model) : m.q 677 = 1 → ¬ m.v 85 ≤ m.v 165 → False := by
  intro h alt
  rw [perm251 m, perm254 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1285 (m : Model) : 1 < m.q 677 → m.v 101 ≤ m.v 85 → False := by
  intro h alt
  rw [perm154 m, perm152 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1286 (m : Model) : m.q 677 < 1 → m.v 85 ≤ m.v 101 → False := by
  intro h alt
  rw [perm152 m, perm154 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1289 (m : Model) : 1 < m.q 677 → m.v 101 ≤ m.v 84 → False := by
  intro h alt
  rw [perm145 m, perm142 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1290 (m : Model) : m.q 677 < 1 → m.v 84 ≤ m.v 101 → False := by
  intro h alt
  rw [perm142 m, perm145 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1292 (m : Model) : m.q 677 = 1 → ¬ m.v 101 ≤ m.v 84 → False := by
  intro h alt
  rw [perm145 m, perm142 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1293 (m : Model) : 1 < m.q 677 → m.v 85 ≤ m.v 84 → False := by
  intro h alt
  rw [perm125 m, perm124 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1294 (m : Model) : m.q 677 < 1 → m.v 84 ≤ m.v 85 → False := by
  intro h alt
  rw [perm124 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1295 (m : Model) : m.q 677 = 1 → ¬ m.v 84 ≤ m.v 85 → False := by
  intro h alt
  rw [perm124 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1297 (m : Model) : ¬ 1 < m.q 678 → ¬ m.q 678 < 1 → ¬ m.q 678 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1300 (m : Model) : m.q 678 < 1 → m.q 678 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1301 (m : Model) : ¬ m.q 678 < 1 → ¬ 1 < m.q 742 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1302 (m : Model) : 1 < m.q 678 → ¬ 1 < m.q 742 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))


end RectangularCircumradii.Signed.GPEight
