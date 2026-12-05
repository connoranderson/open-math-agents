import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1303 (m : Model) : ¬ m.q 678 < 1 → ¬ 1 < m.q 686 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1304 (m : Model) : 1 < m.q 678 → ¬ 1 < m.q 686 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1305 (m : Model) : ¬ m.q 678 < 1 → ¬ 1 < m.q 679 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1306 (m : Model) : 1 < m.q 678 → ¬ 1 < m.q 679 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c1307 (m : Model) : 1 < m.q 678 → m.v 166 ≤ m.v 102 → False := by
  intro h alt
  rw [perm462 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1308 (m : Model) : m.q 678 < 1 → m.v 102 ≤ m.v 166 → False := by
  intro h alt
  rw [perm461 m, perm462 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1310 (m : Model) : m.q 678 = 1 → ¬ m.v 166 ≤ m.v 102 → False := by
  intro h alt
  rw [perm462 m, perm461 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1312 (m : Model) : m.q 678 < 1 → m.v 86 ≤ m.v 166 → False := by
  intro h alt
  rw [perm261 m, perm264 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1315 (m : Model) : 1 < m.q 678 → m.v 166 ≤ m.v 84 → False := by
  intro h alt
  rw [perm246 m, perm241 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1316 (m : Model) : m.q 678 < 1 → m.v 84 ≤ m.v 166 → False := by
  intro h alt
  rw [perm241 m, perm246 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1317 (m : Model) : m.q 678 = 1 → ¬ m.v 84 ≤ m.v 166 → False := by
  intro h alt
  rw [perm241 m, perm246 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1320 (m : Model) : m.q 678 < 1 → m.v 86 ≤ m.v 102 → False := by
  intro h alt
  rw [perm162 m, perm164 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1324 (m : Model) : m.q 678 < 1 → m.v 84 ≤ m.v 102 → False := by
  intro h alt
  rw [perm142 m, perm146 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1325 (m : Model) : m.q 678 = 1 → ¬ m.v 84 ≤ m.v 102 → False := by
  intro h alt
  rw [perm142 m, perm146 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1328 (m : Model) : m.q 678 < 1 → m.v 84 ≤ m.v 86 → False := by
  intro h alt
  rw [perm124 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1329 (m : Model) : m.q 678 = 1 → ¬ m.v 84 ≤ m.v 86 → False := by
  intro h alt
  rw [perm124 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1331 (m : Model) : ¬ 1 < m.q 679 → ¬ m.q 679 < 1 → ¬ m.q 679 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1333 (m : Model) : 1 < m.q 679 → m.q 679 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1334 (m : Model) : m.q 679 < 1 → m.q 679 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1335 (m : Model) : ¬ m.q 679 < 1 → ¬ 1 < m.q 743 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1336 (m : Model) : 1 < m.q 679 → ¬ 1 < m.q 743 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c1337 (m : Model) : ¬ m.q 679 < 1 → ¬ 1 < m.q 687 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1338 (m : Model) : 1 < m.q 679 → ¬ 1 < m.q 687 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1339 (m : Model) : 1 < m.q 679 → m.v 167 ≤ m.v 103 → False := by
  intro h alt
  rw [perm472 m, perm471 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1340 (m : Model) : m.q 679 < 1 → m.v 103 ≤ m.v 167 → False := by
  intro h alt
  rw [perm471 m, perm472 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1343 (m : Model) : 1 < m.q 679 → m.v 167 ≤ m.v 87 → False := by
  intro h alt
  rw [perm274 m, perm271 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1344 (m : Model) : m.q 679 < 1 → m.v 87 ≤ m.v 167 → False := by
  intro h alt
  rw [perm271 m, perm274 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1347 (m : Model) : 1 < m.q 679 → m.v 167 ≤ m.v 84 → False := by
  intro h alt
  rw [perm247 m, perm241 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1348 (m : Model) : m.q 679 < 1 → m.v 84 ≤ m.v 167 → False := by
  intro h alt
  rw [perm241 m, perm247 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1349 (m : Model) : m.q 679 = 1 → ¬ m.v 84 ≤ m.v 167 → False := by
  intro h alt
  rw [perm241 m, perm247 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1352 (m : Model) : m.q 679 < 1 → m.v 87 ≤ m.v 103 → False := by
  intro h alt
  rw [perm172 m, perm174 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1356 (m : Model) : m.q 679 < 1 → m.v 84 ≤ m.v 103 → False := by
  intro h alt
  rw [perm142 m, perm147 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1357 (m : Model) : m.q 679 = 1 → ¬ m.v 84 ≤ m.v 103 → False := by
  intro h alt
  rw [perm142 m, perm147 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1359 (m : Model) : 1 < m.q 679 → m.v 87 ≤ m.v 84 → False := by
  intro h alt
  rw [perm127 m, perm124 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1360 (m : Model) : m.q 679 < 1 → m.v 84 ≤ m.v 87 → False := by
  intro h alt
  rw [perm124 m, perm127 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1363 (m : Model) : ¬ 1 < m.q 686 → ¬ m.q 686 < 1 → ¬ m.q 686 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1365 (m : Model) : 1 < m.q 686 → m.q 686 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1366 (m : Model) : m.q 686 < 1 → m.q 686 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1367 (m : Model) : ¬ m.q 686 < 1 → ¬ 1 < m.q 750 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1368 (m : Model) : 1 < m.q 686 → ¬ 1 < m.q 750 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1369 (m : Model) : ¬ m.q 686 < 1 → ¬ 1 < m.q 687 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1370 (m : Model) : 1 < m.q 686 → ¬ 1 < m.q 687 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c1371 (m : Model) : 1 < m.q 686 → m.v 174 ≤ m.v 110 → False := by
  intro h alt
  rw [perm562 m, perm561 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1372 (m : Model) : m.q 686 < 1 → m.v 110 ≤ m.v 174 → False := by
  intro h alt
  rw [perm561 m, perm562 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1374 (m : Model) : m.q 686 = 1 → ¬ m.v 174 ≤ m.v 110 → False := by
  intro h alt
  rw [perm562 m, perm561 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1375 (m : Model) : 1 < m.q 686 → m.v 174 ≤ m.v 86 → False := by
  intro h alt
  rw [perm265 m, perm261 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1376 (m : Model) : m.q 686 < 1 → m.v 86 ≤ m.v 174 → False := by
  intro h alt
  rw [perm261 m, perm265 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1379 (m : Model) : 1 < m.q 686 → m.v 174 ≤ m.v 85 → False := by
  intro h alt
  rw [perm256 m, perm251 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1380 (m : Model) : m.q 686 < 1 → m.v 85 ≤ m.v 174 → False := by
  intro h alt
  rw [perm251 m, perm256 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1383 (m : Model) : 1 < m.q 686 → m.v 110 ≤ m.v 86 → False := by
  intro h alt
  rw [perm165 m, perm162 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1385 (m : Model) : m.q 686 = 1 → ¬ m.v 86 ≤ m.v 110 → False := by
  intro h alt
  rw [perm162 m, perm165 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1387 (m : Model) : 1 < m.q 686 → m.v 110 ≤ m.v 85 → False := by
  intro h alt
  rw [perm156 m, perm152 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1388 (m : Model) : m.q 686 < 1 → m.v 85 ≤ m.v 110 → False := by
  intro h alt
  rw [perm152 m, perm156 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1391 (m : Model) : 1 < m.q 686 → m.v 86 ≤ m.v 85 → False := by
  intro h alt
  rw [perm126 m, perm125 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1392 (m : Model) : m.q 686 < 1 → m.v 85 ≤ m.v 86 → False := by
  intro h alt
  rw [perm125 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1394 (m : Model) : m.q 686 = 1 → ¬ m.v 86 ≤ m.v 85 → False := by
  intro h alt
  rw [perm126 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1395 (m : Model) : ¬ 1 < m.q 687 → ¬ m.q 687 < 1 → ¬ m.q 687 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1397 (m : Model) : 1 < m.q 687 → m.q 687 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1398 (m : Model) : m.q 687 < 1 → m.q 687 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1399 (m : Model) : ¬ m.q 687 < 1 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1400 (m : Model) : 1 < m.q 687 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1401 (m : Model) : ¬ m.q 687 < 1 → ¬ 1 < m.q 695 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1402 (m : Model) : 1 < m.q 687 → ¬ 1 < m.q 695 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c1403 (m : Model) : 1 < m.q 687 → m.v 175 ≤ m.v 111 → False := by
  intro h alt
  rw [perm572 m, perm571 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1404 (m : Model) : m.q 687 < 1 → m.v 111 ≤ m.v 175 → False := by
  intro h alt
  rw [perm571 m, perm572 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1405 (m : Model) : m.q 687 = 1 → ¬ m.v 111 ≤ m.v 175 → False := by
  intro h alt
  rw [perm571 m, perm572 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1406 (m : Model) : m.q 687 = 1 → ¬ m.v 175 ≤ m.v 111 → False := by
  intro h alt
  rw [perm572 m, perm571 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1407 (m : Model) : 1 < m.q 687 → m.v 175 ≤ m.v 87 → False := by
  intro h alt
  rw [perm275 m, perm271 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1408 (m : Model) : m.q 687 < 1 → m.v 87 ≤ m.v 175 → False := by
  intro h alt
  rw [perm271 m, perm275 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1411 (m : Model) : 1 < m.q 687 → m.v 175 ≤ m.v 85 → False := by
  intro h alt
  rw [perm257 m, perm251 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.GPEight
