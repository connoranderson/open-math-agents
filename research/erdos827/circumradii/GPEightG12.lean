import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1412 (m : Model) : m.q 687 < 1 → m.v 85 ≤ m.v 175 → False := by
  intro h alt
  rw [perm251 m, perm257 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1414 (m : Model) : m.q 687 = 1 → ¬ m.v 175 ≤ m.v 85 → False := by
  intro h alt
  rw [perm257 m, perm251 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1415 (m : Model) : 1 < m.q 687 → m.v 111 ≤ m.v 87 → False := by
  intro h alt
  rw [perm175 m, perm172 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1416 (m : Model) : m.q 687 < 1 → m.v 87 ≤ m.v 111 → False := by
  intro h alt
  rw [perm172 m, perm175 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1417 (m : Model) : m.q 687 = 1 → ¬ m.v 87 ≤ m.v 111 → False := by
  intro h alt
  rw [perm172 m, perm175 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1418 (m : Model) : m.q 687 = 1 → ¬ m.v 111 ≤ m.v 87 → False := by
  intro h alt
  rw [perm175 m, perm172 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1419 (m : Model) : 1 < m.q 687 → m.v 111 ≤ m.v 85 → False := by
  intro h alt
  rw [perm157 m, perm152 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1420 (m : Model) : m.q 687 < 1 → m.v 85 ≤ m.v 111 → False := by
  intro h alt
  rw [perm152 m, perm157 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1423 (m : Model) : 1 < m.q 687 → m.v 87 ≤ m.v 85 → False := by
  intro h alt
  rw [perm127 m, perm125 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1424 (m : Model) : m.q 687 < 1 → m.v 85 ≤ m.v 87 → False := by
  intro h alt
  rw [perm125 m, perm127 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1427 (m : Model) : ¬ 1 < m.q 695 → ¬ m.q 695 < 1 → ¬ m.q 695 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1429 (m : Model) : 1 < m.q 695 → m.q 695 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1431 (m : Model) : ¬ m.q 695 < 1 → ¬ 1 < m.q 759 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1432 (m : Model) : 1 < m.q 695 → ¬ 1 < m.q 759 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c1433 (m : Model) : 1 < m.q 695 → m.v 183 ≤ m.v 119 → False := by
  intro h alt
  rw [perm672 m, perm671 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1434 (m : Model) : m.q 695 < 1 → m.v 119 ≤ m.v 183 → False := by
  intro h alt
  rw [perm671 m, perm672 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1435 (m : Model) : m.q 695 = 1 → ¬ m.v 119 ≤ m.v 183 → False := by
  intro h alt
  rw [perm671 m, perm672 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1437 (m : Model) : 1 < m.q 695 → m.v 183 ≤ m.v 87 → False := by
  intro h alt
  rw [perm276 m, perm271 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1439 (m : Model) : m.q 695 = 1 → ¬ m.v 87 ≤ m.v 183 → False := by
  intro h alt
  rw [perm271 m, perm276 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1440 (m : Model) : m.q 695 = 1 → ¬ m.v 183 ≤ m.v 87 → False := by
  intro h alt
  rw [perm276 m, perm271 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1441 (m : Model) : 1 < m.q 695 → m.v 183 ≤ m.v 86 → False := by
  intro h alt
  rw [perm267 m, perm261 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1444 (m : Model) : m.q 695 = 1 → ¬ m.v 183 ≤ m.v 86 → False := by
  intro h alt
  rw [perm267 m, perm261 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1449 (m : Model) : 1 < m.q 695 → m.v 119 ≤ m.v 86 → False := by
  intro h alt
  rw [perm167 m, perm162 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1452 (m : Model) : m.q 695 = 1 → ¬ m.v 119 ≤ m.v 86 → False := by
  intro h alt
  rw [perm167 m, perm162 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1453 (m : Model) : 1 < m.q 695 → m.v 87 ≤ m.v 86 → False := by
  intro h alt
  rw [perm127 m, perm126 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1456 (m : Model) : m.q 695 = 1 → ¬ m.v 87 ≤ m.v 86 → False := by
  intro h alt
  rw [perm127 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1457 (m : Model) : ¬ 1 < m.q 741 → ¬ m.q 741 < 1 → ¬ m.q 741 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1458 (m : Model) : 1 < m.q 741 → m.q 741 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c1459 (m : Model) : 1 < m.q 741 → m.q 741 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1460 (m : Model) : m.q 741 < 1 → m.q 741 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1461 (m : Model) : ¬ m.q 741 < 1 → ¬ 1 < m.q 1253 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1462 (m : Model) : 1 < m.q 741 → ¬ 1 < m.q 1253 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c1463 (m : Model) : ¬ m.q 741 < 1 → ¬ 1 < m.q 742 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1464 (m : Model) : 1 < m.q 741 → ¬ 1 < m.q 742 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c1465 (m : Model) : 1 < m.q 741 → m.v 229 ≤ m.v 101 → False := by
  intro h alt
  rw [perm453 m, perm451 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1466 (m : Model) : m.q 741 < 1 → m.v 101 ≤ m.v 229 → False := by
  intro h alt
  rw [perm451 m, perm453 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1467 (m : Model) : m.q 741 = 1 → ¬ m.v 101 ≤ m.v 229 → False := by
  intro h alt
  rw [perm451 m, perm453 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1468 (m : Model) : m.q 741 = 1 → ¬ m.v 229 ≤ m.v 101 → False := by
  intro h alt
  rw [perm453 m, perm451 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1469 (m : Model) : 1 < m.q 741 → m.v 229 ≤ m.v 93 → False := by
  intro h alt
  rw [perm354 m, perm351 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1470 (m : Model) : m.q 741 < 1 → m.v 93 ≤ m.v 229 → False := by
  intro h alt
  rw [perm351 m, perm354 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1471 (m : Model) : m.q 741 = 1 → ¬ m.v 93 ≤ m.v 229 → False := by
  intro h alt
  rw [perm351 m, perm354 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1472 (m : Model) : m.q 741 = 1 → ¬ m.v 229 ≤ m.v 93 → False := by
  intro h alt
  rw [perm354 m, perm351 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1473 (m : Model) : 1 < m.q 741 → m.v 229 ≤ m.v 92 → False := by
  intro h alt
  rw [perm345 m, perm341 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1474 (m : Model) : m.q 741 < 1 → m.v 92 ≤ m.v 229 → False := by
  intro h alt
  rw [perm341 m, perm345 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1475 (m : Model) : m.q 741 = 1 → ¬ m.v 92 ≤ m.v 229 → False := by
  intro h alt
  rw [perm341 m, perm345 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1476 (m : Model) : m.q 741 = 1 → ¬ m.v 229 ≤ m.v 92 → False := by
  intro h alt
  rw [perm345 m, perm341 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1477 (m : Model) : 1 < m.q 741 → m.v 101 ≤ m.v 93 → False := by
  intro h alt
  rw [perm154 m, perm153 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1478 (m : Model) : m.q 741 < 1 → m.v 93 ≤ m.v 101 → False := by
  intro h alt
  rw [perm153 m, perm154 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1479 (m : Model) : m.q 741 = 1 → ¬ m.v 93 ≤ m.v 101 → False := by
  intro h alt
  rw [perm153 m, perm154 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1481 (m : Model) : 1 < m.q 741 → m.v 101 ≤ m.v 92 → False := by
  intro h alt
  rw [perm145 m, perm143 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1482 (m : Model) : m.q 741 < 1 → m.v 92 ≤ m.v 101 → False := by
  intro h alt
  rw [perm143 m, perm145 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1483 (m : Model) : m.q 741 = 1 → ¬ m.v 92 ≤ m.v 101 → False := by
  intro h alt
  rw [perm143 m, perm145 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1485 (m : Model) : 1 < m.q 741 → m.v 93 ≤ m.v 92 → False := by
  intro h alt
  rw [perm135 m, perm134 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1486 (m : Model) : m.q 741 < 1 → m.v 92 ≤ m.v 93 → False := by
  intro h alt
  rw [perm134 m, perm135 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1489 (m : Model) : ¬ 1 < m.q 742 → ¬ m.q 742 < 1 → ¬ m.q 742 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1491 (m : Model) : 1 < m.q 742 → m.q 742 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1492 (m : Model) : m.q 742 < 1 → m.q 742 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1493 (m : Model) : ¬ m.q 742 < 1 → ¬ 1 < m.q 1254 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1494 (m : Model) : 1 < m.q 742 → ¬ 1 < m.q 1254 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c1495 (m : Model) : ¬ m.q 742 < 1 → ¬ 1 < m.q 750 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1496 (m : Model) : 1 < m.q 742 → ¬ 1 < m.q 750 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1497 (m : Model) : ¬ m.q 742 < 1 → ¬ 1 < m.q 743 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1498 (m : Model) : 1 < m.q 742 → ¬ 1 < m.q 743 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c1499 (m : Model) : 1 < m.q 742 → m.v 230 ≤ m.v 102 → False := by
  intro h alt
  rw [perm463 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1500 (m : Model) : m.q 742 < 1 → m.v 102 ≤ m.v 230 → False := by
  intro h alt
  rw [perm461 m, perm463 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1501 (m : Model) : m.q 742 = 1 → ¬ m.v 102 ≤ m.v 230 → False := by
  intro h alt
  rw [perm461 m, perm463 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1502 (m : Model) : m.q 742 = 1 → ¬ m.v 230 ≤ m.v 102 → False := by
  intro h alt
  rw [perm463 m, perm461 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1503 (m : Model) : 1 < m.q 742 → m.v 230 ≤ m.v 94 → False := by
  intro h alt
  rw [perm364 m, perm361 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1504 (m : Model) : m.q 742 < 1 → m.v 94 ≤ m.v 230 → False := by
  intro h alt
  rw [perm361 m, perm364 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1505 (m : Model) : m.q 742 = 1 → ¬ m.v 94 ≤ m.v 230 → False := by
  intro h alt
  rw [perm361 m, perm364 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge


end RectangularCircumradii.Signed.GPEight
