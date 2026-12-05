import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1604 (m : Model) : m.q 751 < 1 → m.v 95 ≤ m.v 239 → False := by
  intro h alt
  rw [perm371 m, perm375 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1606 (m : Model) : m.q 751 = 1 → ¬ m.v 239 ≤ m.v 95 → False := by
  intro h alt
  rw [perm375 m, perm371 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1607 (m : Model) : 1 < m.q 751 → m.v 239 ≤ m.v 93 → False := by
  intro h alt
  rw [perm357 m, perm351 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1608 (m : Model) : m.q 751 < 1 → m.v 93 ≤ m.v 239 → False := by
  intro h alt
  rw [perm351 m, perm357 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1610 (m : Model) : m.q 751 = 1 → ¬ m.v 239 ≤ m.v 93 → False := by
  intro h alt
  rw [perm357 m, perm351 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1611 (m : Model) : 1 < m.q 751 → m.v 111 ≤ m.v 95 → False := by
  intro h alt
  rw [perm175 m, perm173 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1612 (m : Model) : m.q 751 < 1 → m.v 95 ≤ m.v 111 → False := by
  intro h alt
  rw [perm173 m, perm175 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1613 (m : Model) : m.q 751 = 1 → ¬ m.v 95 ≤ m.v 111 → False := by
  intro h alt
  rw [perm173 m, perm175 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1615 (m : Model) : 1 < m.q 751 → m.v 111 ≤ m.v 93 → False := by
  intro h alt
  rw [perm157 m, perm153 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1616 (m : Model) : m.q 751 < 1 → m.v 93 ≤ m.v 111 → False := by
  intro h alt
  rw [perm153 m, perm157 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1619 (m : Model) : 1 < m.q 751 → m.v 95 ≤ m.v 93 → False := by
  intro h alt
  rw [perm137 m, perm135 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1620 (m : Model) : m.q 751 < 1 → m.v 93 ≤ m.v 95 → False := by
  intro h alt
  rw [perm135 m, perm137 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1625 (m : Model) : 1 < m.q 759 → m.q 759 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1631 (m : Model) : 1 < m.q 759 → m.v 247 ≤ m.v 119 → False := by
  intro h alt
  rw [perm673 m, perm671 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1635 (m : Model) : 1 < m.q 759 → m.v 247 ≤ m.v 95 → False := by
  intro h alt
  rw [perm376 m, perm371 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1639 (m : Model) : 1 < m.q 759 → m.v 247 ≤ m.v 94 → False := by
  intro h alt
  rw [perm367 m, perm361 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1642 (m : Model) : m.q 759 = 1 → ¬ m.v 247 ≤ m.v 94 → False := by
  intro h alt
  rw [perm367 m, perm361 m] at alt
  change m.x 1 * m.x 3 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1643 (m : Model) : 1 < m.q 759 → m.v 119 ≤ m.v 95 → False := by
  intro h alt
  rw [perm176 m, perm173 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1647 (m : Model) : 1 < m.q 759 → m.v 119 ≤ m.v 94 → False := by
  intro h alt
  rw [perm167 m, perm163 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1651 (m : Model) : 1 < m.q 759 → m.v 95 ≤ m.v 94 → False := by
  intro h alt
  rw [perm137 m, perm136 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1657 (m : Model) : 1 < m.q 814 → m.q 814 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1658 (m : Model) : m.q 814 < 1 → m.q 814 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1659 (m : Model) : ¬ m.q 814 < 1 → ¬ 1 < m.q 1326 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1660 (m : Model) : 1 < m.q 814 → ¬ 1 < m.q 1326 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1663 (m : Model) : 1 < m.q 814 → m.v 302 ≤ m.v 110 → False := by
  intro h alt
  rw [perm564 m, perm561 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1664 (m : Model) : m.q 814 < 1 → m.v 110 ≤ m.v 302 → False := by
  intro h alt
  rw [perm561 m, perm564 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1667 (m : Model) : 1 < m.q 814 → m.v 302 ≤ m.v 102 → False := by
  intro h alt
  rw [perm465 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1668 (m : Model) : m.q 814 < 1 → m.v 102 ≤ m.v 302 → False := by
  intro h alt
  rw [perm461 m, perm465 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1671 (m : Model) : 1 < m.q 814 → m.v 302 ≤ m.v 101 → False := by
  intro h alt
  rw [perm456 m, perm451 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1672 (m : Model) : m.q 814 < 1 → m.v 101 ≤ m.v 302 → False := by
  intro h alt
  rw [perm451 m, perm456 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1674 (m : Model) : m.q 814 = 1 → ¬ m.v 302 ≤ m.v 101 → False := by
  intro h alt
  rw [perm456 m, perm451 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1675 (m : Model) : 1 < m.q 814 → m.v 110 ≤ m.v 102 → False := by
  intro h alt
  rw [perm165 m, perm164 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1676 (m : Model) : m.q 814 < 1 → m.v 102 ≤ m.v 110 → False := by
  intro h alt
  rw [perm164 m, perm165 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1679 (m : Model) : 1 < m.q 814 → m.v 110 ≤ m.v 101 → False := by
  intro h alt
  rw [perm156 m, perm154 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1680 (m : Model) : m.q 814 < 1 → m.v 101 ≤ m.v 110 → False := by
  intro h alt
  rw [perm154 m, perm156 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1683 (m : Model) : 1 < m.q 814 → m.v 102 ≤ m.v 101 → False := by
  intro h alt
  rw [perm146 m, perm145 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1689 (m : Model) : 1 < m.q 815 → m.q 815 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1690 (m : Model) : m.q 815 < 1 → m.q 815 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1691 (m : Model) : ¬ m.q 815 < 1 → ¬ 1 < m.q 1327 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1692 (m : Model) : 1 < m.q 815 → ¬ 1 < m.q 1327 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1694 (m : Model) : 1 < m.q 815 → ¬ 1 < m.q 823 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c1695 (m : Model) : 1 < m.q 815 → m.v 303 ≤ m.v 111 → False := by
  intro h alt
  rw [perm574 m, perm571 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1696 (m : Model) : m.q 815 < 1 → m.v 111 ≤ m.v 303 → False := by
  intro h alt
  rw [perm571 m, perm574 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1699 (m : Model) : 1 < m.q 815 → m.v 303 ≤ m.v 103 → False := by
  intro h alt
  rw [perm475 m, perm471 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1700 (m : Model) : m.q 815 < 1 → m.v 103 ≤ m.v 303 → False := by
  intro h alt
  rw [perm471 m, perm475 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1703 (m : Model) : 1 < m.q 815 → m.v 303 ≤ m.v 101 → False := by
  intro h alt
  rw [perm457 m, perm451 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1704 (m : Model) : m.q 815 < 1 → m.v 101 ≤ m.v 303 → False := by
  intro h alt
  rw [perm451 m, perm457 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1707 (m : Model) : 1 < m.q 815 → m.v 111 ≤ m.v 103 → False := by
  intro h alt
  rw [perm175 m, perm174 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1711 (m : Model) : 1 < m.q 815 → m.v 111 ≤ m.v 101 → False := by
  intro h alt
  rw [perm157 m, perm154 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1715 (m : Model) : 1 < m.q 815 → m.v 103 ≤ m.v 101 → False := by
  intro h alt
  rw [perm147 m, perm145 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1721 (m : Model) : 1 < m.q 823 → m.q 823 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1727 (m : Model) : 1 < m.q 823 → m.v 311 ≤ m.v 119 → False := by
  intro h alt
  rw [perm674 m, perm671 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1735 (m : Model) : 1 < m.q 823 → m.v 311 ≤ m.v 102 → False := by
  intro h alt
  rw [perm467 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1739 (m : Model) : 1 < m.q 823 → m.v 119 ≤ m.v 103 → False := by
  intro h alt
  rw [perm176 m, perm174 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1743 (m : Model) : 1 < m.q 823 → m.v 119 ≤ m.v 102 → False := by
  intro h alt
  rw [perm167 m, perm164 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1747 (m : Model) : 1 < m.q 823 → m.v 103 ≤ m.v 102 → False := by
  intro h alt
  rw [perm147 m, perm146 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1753 (m : Model) : 1 < m.q 887 → m.q 887 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1756 (m : Model) : 1 < m.q 887 → ¬ 1 < m.q 1399 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c1769 (m : Model) : 1 < m.q 887 → m.v 119 ≤ m.v 111 → False := by
  intro h alt
  rw [perm176 m, perm175 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1773 (m : Model) : 1 < m.q 887 → m.v 119 ≤ m.v 110 → False := by
  intro h alt
  rw [perm167 m, perm165 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1777 (m : Model) : 1 < m.q 887 → m.v 111 ≤ m.v 110 → False := by
  intro h alt
  rw [perm157 m, perm156 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1781 (m : Model) : ¬ 1 < m.q 1253 → ¬ m.q 1253 < 1 → ¬ m.q 1253 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1782 (m : Model) : 1 < m.q 1253 → m.q 1253 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c1783 (m : Model) : 1 < m.q 1253 → m.q 1253 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1784 (m : Model) : m.q 1253 < 1 → m.q 1253 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1785 (m : Model) : ¬ m.q 1253 < 1 → ¬ 1 < m.q 1254 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1786 (m : Model) : 1 < m.q 1253 → ¬ 1 < m.q 1254 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c1787 (m : Model) : 1 < m.q 1253 → m.v 229 ≤ m.v 165 → False := by
  intro h alt
  rw [perm453 m, perm452 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1788 (m : Model) : m.q 1253 < 1 → m.v 165 ≤ m.v 229 → False := by
  intro h alt
  rw [perm452 m, perm453 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1790 (m : Model) : m.q 1253 = 1 → ¬ m.v 229 ≤ m.v 165 → False := by
  intro h alt
  rw [perm453 m, perm452 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le


end RectangularCircumradii.Signed.GPEight
