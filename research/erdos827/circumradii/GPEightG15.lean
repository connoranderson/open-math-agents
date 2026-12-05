import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1791 (m : Model) : 1 < m.q 1253 → m.v 229 ≤ m.v 157 → False := by
  intro h alt
  rw [perm354 m, perm352 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1792 (m : Model) : m.q 1253 < 1 → m.v 157 ≤ m.v 229 → False := by
  intro h alt
  rw [perm352 m, perm354 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1793 (m : Model) : m.q 1253 = 1 → ¬ m.v 157 ≤ m.v 229 → False := by
  intro h alt
  rw [perm352 m, perm354 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1794 (m : Model) : m.q 1253 = 1 → ¬ m.v 229 ≤ m.v 157 → False := by
  intro h alt
  rw [perm354 m, perm352 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1795 (m : Model) : 1 < m.q 1253 → m.v 229 ≤ m.v 156 → False := by
  intro h alt
  rw [perm345 m, perm342 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1796 (m : Model) : m.q 1253 < 1 → m.v 156 ≤ m.v 229 → False := by
  intro h alt
  rw [perm342 m, perm345 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1797 (m : Model) : m.q 1253 = 1 → ¬ m.v 156 ≤ m.v 229 → False := by
  intro h alt
  rw [perm342 m, perm345 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1798 (m : Model) : m.q 1253 = 1 → ¬ m.v 229 ≤ m.v 156 → False := by
  intro h alt
  rw [perm345 m, perm342 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1799 (m : Model) : 1 < m.q 1253 → m.v 165 ≤ m.v 157 → False := by
  intro h alt
  rw [perm254 m, perm253 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1800 (m : Model) : m.q 1253 < 1 → m.v 157 ≤ m.v 165 → False := by
  intro h alt
  rw [perm253 m, perm254 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1801 (m : Model) : m.q 1253 = 1 → ¬ m.v 157 ≤ m.v 165 → False := by
  intro h alt
  rw [perm253 m, perm254 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1803 (m : Model) : 1 < m.q 1253 → m.v 165 ≤ m.v 156 → False := by
  intro h alt
  rw [perm245 m, perm243 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1804 (m : Model) : m.q 1253 < 1 → m.v 156 ≤ m.v 165 → False := by
  intro h alt
  rw [perm243 m, perm245 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1805 (m : Model) : m.q 1253 = 1 → ¬ m.v 156 ≤ m.v 165 → False := by
  intro h alt
  rw [perm243 m, perm245 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1807 (m : Model) : 1 < m.q 1253 → m.v 157 ≤ m.v 156 → False := by
  intro h alt
  rw [perm235 m, perm234 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1808 (m : Model) : m.q 1253 < 1 → m.v 156 ≤ m.v 157 → False := by
  intro h alt
  rw [perm234 m, perm235 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1810 (m : Model) : m.q 1253 = 1 → ¬ m.v 157 ≤ m.v 156 → False := by
  intro h alt
  rw [perm235 m, perm234 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1811 (m : Model) : ¬ 1 < m.q 1254 → ¬ m.q 1254 < 1 → ¬ m.q 1254 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1812 (m : Model) : 1 < m.q 1254 → m.q 1254 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c1813 (m : Model) : 1 < m.q 1254 → m.q 1254 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1814 (m : Model) : m.q 1254 < 1 → m.q 1254 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1815 (m : Model) : ¬ m.q 1254 < 1 → ¬ 1 < m.q 1262 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1816 (m : Model) : 1 < m.q 1254 → ¬ 1 < m.q 1262 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1817 (m : Model) : ¬ m.q 1254 < 1 → ¬ 1 < m.q 1255 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1818 (m : Model) : 1 < m.q 1254 → ¬ 1 < m.q 1255 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c1819 (m : Model) : 1 < m.q 1254 → m.v 230 ≤ m.v 166 → False := by
  intro h alt
  rw [perm463 m, perm462 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1820 (m : Model) : m.q 1254 < 1 → m.v 166 ≤ m.v 230 → False := by
  intro h alt
  rw [perm462 m, perm463 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1821 (m : Model) : m.q 1254 = 1 → ¬ m.v 166 ≤ m.v 230 → False := by
  intro h alt
  rw [perm462 m, perm463 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1822 (m : Model) : m.q 1254 = 1 → ¬ m.v 230 ≤ m.v 166 → False := by
  intro h alt
  rw [perm463 m, perm462 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1823 (m : Model) : 1 < m.q 1254 → m.v 230 ≤ m.v 158 → False := by
  intro h alt
  rw [perm364 m, perm362 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1824 (m : Model) : m.q 1254 < 1 → m.v 158 ≤ m.v 230 → False := by
  intro h alt
  rw [perm362 m, perm364 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1825 (m : Model) : m.q 1254 = 1 → ¬ m.v 158 ≤ m.v 230 → False := by
  intro h alt
  rw [perm362 m, perm364 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1827 (m : Model) : 1 < m.q 1254 → m.v 230 ≤ m.v 156 → False := by
  intro h alt
  rw [perm346 m, perm342 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1828 (m : Model) : m.q 1254 < 1 → m.v 156 ≤ m.v 230 → False := by
  intro h alt
  rw [perm342 m, perm346 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1829 (m : Model) : m.q 1254 = 1 → ¬ m.v 156 ≤ m.v 230 → False := by
  intro h alt
  rw [perm342 m, perm346 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1831 (m : Model) : 1 < m.q 1254 → m.v 166 ≤ m.v 158 → False := by
  intro h alt
  rw [perm264 m, perm263 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1832 (m : Model) : m.q 1254 < 1 → m.v 158 ≤ m.v 166 → False := by
  intro h alt
  rw [perm263 m, perm264 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1833 (m : Model) : m.q 1254 = 1 → ¬ m.v 158 ≤ m.v 166 → False := by
  intro h alt
  rw [perm263 m, perm264 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1835 (m : Model) : 1 < m.q 1254 → m.v 166 ≤ m.v 156 → False := by
  intro h alt
  rw [perm246 m, perm243 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1837 (m : Model) : m.q 1254 = 1 → ¬ m.v 156 ≤ m.v 166 → False := by
  intro h alt
  rw [perm243 m, perm246 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1839 (m : Model) : 1 < m.q 1254 → m.v 158 ≤ m.v 156 → False := by
  intro h alt
  rw [perm236 m, perm234 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1840 (m : Model) : m.q 1254 < 1 → m.v 156 ≤ m.v 158 → False := by
  intro h alt
  rw [perm234 m, perm236 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1841 (m : Model) : m.q 1254 = 1 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro h alt
  rw [perm234 m, perm236 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1842 (m : Model) : m.q 1254 = 1 → ¬ m.v 158 ≤ m.v 156 → False := by
  intro h alt
  rw [perm236 m, perm234 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1843 (m : Model) : ¬ 1 < m.q 1255 → ¬ m.q 1255 < 1 → ¬ m.q 1255 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1845 (m : Model) : 1 < m.q 1255 → m.q 1255 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1846 (m : Model) : m.q 1255 < 1 → m.q 1255 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1847 (m : Model) : ¬ m.q 1255 < 1 → ¬ 1 < m.q 1263 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1848 (m : Model) : 1 < m.q 1255 → ¬ 1 < m.q 1263 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c1849 (m : Model) : 1 < m.q 1255 → m.v 231 ≤ m.v 167 → False := by
  intro h alt
  rw [perm473 m, perm472 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1850 (m : Model) : m.q 1255 < 1 → m.v 167 ≤ m.v 231 → False := by
  intro h alt
  rw [perm472 m, perm473 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1852 (m : Model) : m.q 1255 = 1 → ¬ m.v 231 ≤ m.v 167 → False := by
  intro h alt
  rw [perm473 m, perm472 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1853 (m : Model) : 1 < m.q 1255 → m.v 231 ≤ m.v 159 → False := by
  intro h alt
  rw [perm374 m, perm372 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1855 (m : Model) : m.q 1255 = 1 → ¬ m.v 159 ≤ m.v 231 → False := by
  intro h alt
  rw [perm372 m, perm374 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1857 (m : Model) : 1 < m.q 1255 → m.v 231 ≤ m.v 156 → False := by
  intro h alt
  rw [perm347 m, perm342 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1858 (m : Model) : m.q 1255 < 1 → m.v 156 ≤ m.v 231 → False := by
  intro h alt
  rw [perm342 m, perm347 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1859 (m : Model) : m.q 1255 = 1 → ¬ m.v 156 ≤ m.v 231 → False := by
  intro h alt
  rw [perm342 m, perm347 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1860 (m : Model) : m.q 1255 = 1 → ¬ m.v 231 ≤ m.v 156 → False := by
  intro h alt
  rw [perm347 m, perm342 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1861 (m : Model) : 1 < m.q 1255 → m.v 167 ≤ m.v 159 → False := by
  intro h alt
  rw [perm274 m, perm273 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1865 (m : Model) : 1 < m.q 1255 → m.v 167 ≤ m.v 156 → False := by
  intro h alt
  rw [perm247 m, perm243 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1866 (m : Model) : m.q 1255 < 1 → m.v 156 ≤ m.v 167 → False := by
  intro h alt
  rw [perm243 m, perm247 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1867 (m : Model) : m.q 1255 = 1 → ¬ m.v 156 ≤ m.v 167 → False := by
  intro h alt
  rw [perm243 m, perm247 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1868 (m : Model) : m.q 1255 = 1 → ¬ m.v 167 ≤ m.v 156 → False := by
  intro h alt
  rw [perm247 m, perm243 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1869 (m : Model) : 1 < m.q 1255 → m.v 159 ≤ m.v 156 → False := by
  intro h alt
  rw [perm237 m, perm234 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1870 (m : Model) : m.q 1255 < 1 → m.v 156 ≤ m.v 159 → False := by
  intro h alt
  rw [perm234 m, perm237 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1872 (m : Model) : m.q 1255 = 1 → ¬ m.v 159 ≤ m.v 156 → False := by
  intro h alt
  rw [perm237 m, perm234 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1873 (m : Model) : ¬ 1 < m.q 1262 → ¬ m.q 1262 < 1 → ¬ m.q 1262 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1875 (m : Model) : 1 < m.q 1262 → m.q 1262 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1877 (m : Model) : ¬ m.q 1262 < 1 → ¬ 1 < m.q 1326 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1878 (m : Model) : 1 < m.q 1262 → ¬ 1 < m.q 1326 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))


end RectangularCircumradii.Signed.GPEight
