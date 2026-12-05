import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1506 (m : Model) : m.q 742 = 1 → ¬ m.v 230 ≤ m.v 94 → False := by
  intro h alt
  rw [perm364 m, perm361 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1507 (m : Model) : 1 < m.q 742 → m.v 230 ≤ m.v 92 → False := by
  intro h alt
  rw [perm346 m, perm341 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1508 (m : Model) : m.q 742 < 1 → m.v 92 ≤ m.v 230 → False := by
  intro h alt
  rw [perm341 m, perm346 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1509 (m : Model) : m.q 742 = 1 → ¬ m.v 92 ≤ m.v 230 → False := by
  intro h alt
  rw [perm341 m, perm346 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1510 (m : Model) : m.q 742 = 1 → ¬ m.v 230 ≤ m.v 92 → False := by
  intro h alt
  rw [perm346 m, perm341 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1511 (m : Model) : 1 < m.q 742 → m.v 102 ≤ m.v 94 → False := by
  intro h alt
  rw [perm164 m, perm163 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1512 (m : Model) : m.q 742 < 1 → m.v 94 ≤ m.v 102 → False := by
  intro h alt
  rw [perm163 m, perm164 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1513 (m : Model) : m.q 742 = 1 → ¬ m.v 94 ≤ m.v 102 → False := by
  intro h alt
  rw [perm163 m, perm164 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1515 (m : Model) : 1 < m.q 742 → m.v 102 ≤ m.v 92 → False := by
  intro h alt
  rw [perm146 m, perm143 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1516 (m : Model) : m.q 742 < 1 → m.v 92 ≤ m.v 102 → False := by
  intro h alt
  rw [perm143 m, perm146 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1517 (m : Model) : m.q 742 = 1 → ¬ m.v 92 ≤ m.v 102 → False := by
  intro h alt
  rw [perm143 m, perm146 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1519 (m : Model) : 1 < m.q 742 → m.v 94 ≤ m.v 92 → False := by
  intro h alt
  rw [perm136 m, perm134 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1520 (m : Model) : m.q 742 < 1 → m.v 92 ≤ m.v 94 → False := by
  intro h alt
  rw [perm134 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1521 (m : Model) : m.q 742 = 1 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro h alt
  rw [perm134 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1523 (m : Model) : ¬ 1 < m.q 743 → ¬ m.q 743 < 1 → ¬ m.q 743 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1525 (m : Model) : 1 < m.q 743 → m.q 743 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1526 (m : Model) : m.q 743 < 1 → m.q 743 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1527 (m : Model) : ¬ m.q 743 < 1 → ¬ 1 < m.q 1255 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1528 (m : Model) : 1 < m.q 743 → ¬ 1 < m.q 1255 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c1529 (m : Model) : ¬ m.q 743 < 1 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1530 (m : Model) : 1 < m.q 743 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1531 (m : Model) : 1 < m.q 743 → m.v 231 ≤ m.v 103 → False := by
  intro h alt
  rw [perm473 m, perm471 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1532 (m : Model) : m.q 743 < 1 → m.v 103 ≤ m.v 231 → False := by
  intro h alt
  rw [perm471 m, perm473 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1533 (m : Model) : m.q 743 = 1 → ¬ m.v 103 ≤ m.v 231 → False := by
  intro h alt
  rw [perm471 m, perm473 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1535 (m : Model) : 1 < m.q 743 → m.v 231 ≤ m.v 95 → False := by
  intro h alt
  rw [perm374 m, perm371 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1536 (m : Model) : m.q 743 < 1 → m.v 95 ≤ m.v 231 → False := by
  intro h alt
  rw [perm371 m, perm374 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1537 (m : Model) : m.q 743 = 1 → ¬ m.v 95 ≤ m.v 231 → False := by
  intro h alt
  rw [perm371 m, perm374 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1539 (m : Model) : 1 < m.q 743 → m.v 231 ≤ m.v 92 → False := by
  intro h alt
  rw [perm347 m, perm341 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1540 (m : Model) : m.q 743 < 1 → m.v 92 ≤ m.v 231 → False := by
  intro h alt
  rw [perm341 m, perm347 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1542 (m : Model) : m.q 743 = 1 → ¬ m.v 231 ≤ m.v 92 → False := by
  intro h alt
  rw [perm347 m, perm341 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1543 (m : Model) : 1 < m.q 743 → m.v 103 ≤ m.v 95 → False := by
  intro h alt
  rw [perm174 m, perm173 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1544 (m : Model) : m.q 743 < 1 → m.v 95 ≤ m.v 103 → False := by
  intro h alt
  rw [perm173 m, perm174 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1547 (m : Model) : 1 < m.q 743 → m.v 103 ≤ m.v 92 → False := by
  intro h alt
  rw [perm147 m, perm143 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1548 (m : Model) : m.q 743 < 1 → m.v 92 ≤ m.v 103 → False := by
  intro h alt
  rw [perm143 m, perm147 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1551 (m : Model) : 1 < m.q 743 → m.v 95 ≤ m.v 92 → False := by
  intro h alt
  rw [perm137 m, perm134 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1552 (m : Model) : m.q 743 < 1 → m.v 92 ≤ m.v 95 → False := by
  intro h alt
  rw [perm134 m, perm137 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1555 (m : Model) : ¬ 1 < m.q 750 → ¬ m.q 750 < 1 → ¬ m.q 750 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1557 (m : Model) : 1 < m.q 750 → m.q 750 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1558 (m : Model) : m.q 750 < 1 → m.q 750 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1560 (m : Model) : 1 < m.q 750 → ¬ 1 < m.q 1262 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1561 (m : Model) : ¬ m.q 750 < 1 → ¬ 1 < m.q 814 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1562 (m : Model) : 1 < m.q 750 → ¬ 1 < m.q 814 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1563 (m : Model) : ¬ m.q 750 < 1 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1564 (m : Model) : 1 < m.q 750 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c1565 (m : Model) : 1 < m.q 750 → m.v 238 ≤ m.v 110 → False := by
  intro h alt
  rw [perm563 m, perm561 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1566 (m : Model) : m.q 750 < 1 → m.v 110 ≤ m.v 238 → False := by
  intro h alt
  rw [perm561 m, perm563 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1568 (m : Model) : m.q 750 = 1 → ¬ m.v 238 ≤ m.v 110 → False := by
  intro h alt
  rw [perm563 m, perm561 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1569 (m : Model) : 1 < m.q 750 → m.v 238 ≤ m.v 94 → False := by
  intro h alt
  rw [perm365 m, perm361 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1573 (m : Model) : 1 < m.q 750 → m.v 238 ≤ m.v 93 → False := by
  intro h alt
  rw [perm356 m, perm351 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1574 (m : Model) : m.q 750 < 1 → m.v 93 ≤ m.v 238 → False := by
  intro h alt
  rw [perm351 m, perm356 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1576 (m : Model) : m.q 750 = 1 → ¬ m.v 238 ≤ m.v 93 → False := by
  intro h alt
  rw [perm356 m, perm351 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1577 (m : Model) : 1 < m.q 750 → m.v 110 ≤ m.v 94 → False := by
  intro h alt
  rw [perm165 m, perm163 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1578 (m : Model) : m.q 750 < 1 → m.v 94 ≤ m.v 110 → False := by
  intro h alt
  rw [perm163 m, perm165 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1579 (m : Model) : m.q 750 = 1 → ¬ m.v 94 ≤ m.v 110 → False := by
  intro h alt
  rw [perm163 m, perm165 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1581 (m : Model) : 1 < m.q 750 → m.v 110 ≤ m.v 93 → False := by
  intro h alt
  rw [perm156 m, perm153 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1582 (m : Model) : m.q 750 < 1 → m.v 93 ≤ m.v 110 → False := by
  intro h alt
  rw [perm153 m, perm156 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1585 (m : Model) : 1 < m.q 750 → m.v 94 ≤ m.v 93 → False := by
  intro h alt
  rw [perm136 m, perm135 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1586 (m : Model) : m.q 750 < 1 → m.v 93 ≤ m.v 94 → False := by
  intro h alt
  rw [perm135 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1589 (m : Model) : ¬ 1 < m.q 751 → ¬ m.q 751 < 1 → ¬ m.q 751 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1591 (m : Model) : 1 < m.q 751 → m.q 751 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1592 (m : Model) : m.q 751 < 1 → m.q 751 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1593 (m : Model) : ¬ m.q 751 < 1 → ¬ 1 < m.q 1263 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1594 (m : Model) : 1 < m.q 751 → ¬ 1 < m.q 1263 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1595 (m : Model) : ¬ m.q 751 < 1 → ¬ 1 < m.q 815 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1596 (m : Model) : 1 < m.q 751 → ¬ 1 < m.q 815 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1597 (m : Model) : ¬ m.q 751 < 1 → ¬ 1 < m.q 759 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1598 (m : Model) : 1 < m.q 751 → ¬ 1 < m.q 759 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c1599 (m : Model) : 1 < m.q 751 → m.v 239 ≤ m.v 111 → False := by
  intro h alt
  rw [perm573 m, perm571 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1600 (m : Model) : m.q 751 < 1 → m.v 111 ≤ m.v 239 → False := by
  intro h alt
  rw [perm571 m, perm573 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1603 (m : Model) : 1 < m.q 751 → m.v 239 ≤ m.v 95 → False := by
  intro h alt
  rw [perm375 m, perm371 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.GPEight
