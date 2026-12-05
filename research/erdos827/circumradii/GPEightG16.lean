import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1879 (m : Model) : ¬ m.q 1262 < 1 → ¬ 1 < m.q 1263 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1880 (m : Model) : 1 < m.q 1262 → ¬ 1 < m.q 1263 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c1881 (m : Model) : 1 < m.q 1262 → m.v 238 ≤ m.v 174 → False := by
  intro h alt
  rw [perm563 m, perm562 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1882 (m : Model) : m.q 1262 < 1 → m.v 174 ≤ m.v 238 → False := by
  intro h alt
  rw [perm562 m, perm563 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1884 (m : Model) : m.q 1262 = 1 → ¬ m.v 238 ≤ m.v 174 → False := by
  intro h alt
  rw [perm563 m, perm562 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1885 (m : Model) : 1 < m.q 1262 → m.v 238 ≤ m.v 158 → False := by
  intro h alt
  rw [perm365 m, perm362 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1888 (m : Model) : m.q 1262 = 1 → ¬ m.v 238 ≤ m.v 158 → False := by
  intro h alt
  rw [perm365 m, perm362 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1889 (m : Model) : 1 < m.q 1262 → m.v 238 ≤ m.v 157 → False := by
  intro h alt
  rw [perm356 m, perm352 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1892 (m : Model) : m.q 1262 = 1 → ¬ m.v 238 ≤ m.v 157 → False := by
  intro h alt
  rw [perm356 m, perm352 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1893 (m : Model) : 1 < m.q 1262 → m.v 174 ≤ m.v 158 → False := by
  intro h alt
  rw [perm265 m, perm263 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1894 (m : Model) : m.q 1262 < 1 → m.v 158 ≤ m.v 174 → False := by
  intro h alt
  rw [perm263 m, perm265 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1897 (m : Model) : 1 < m.q 1262 → m.v 174 ≤ m.v 157 → False := by
  intro h alt
  rw [perm256 m, perm253 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1898 (m : Model) : m.q 1262 < 1 → m.v 157 ≤ m.v 174 → False := by
  intro h alt
  rw [perm253 m, perm256 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1901 (m : Model) : 1 < m.q 1262 → m.v 158 ≤ m.v 157 → False := by
  intro h alt
  rw [perm236 m, perm235 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1905 (m : Model) : ¬ 1 < m.q 1263 → ¬ m.q 1263 < 1 → ¬ m.q 1263 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1906 (m : Model) : 1 < m.q 1263 → m.q 1263 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c1907 (m : Model) : 1 < m.q 1263 → m.q 1263 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1908 (m : Model) : m.q 1263 < 1 → m.q 1263 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1911 (m : Model) : ¬ m.q 1263 < 1 → ¬ 1 < m.q 1271 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1913 (m : Model) : 1 < m.q 1263 → m.v 239 ≤ m.v 175 → False := by
  intro h alt
  rw [perm573 m, perm572 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1914 (m : Model) : m.q 1263 < 1 → m.v 175 ≤ m.v 239 → False := by
  intro h alt
  rw [perm572 m, perm573 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1916 (m : Model) : m.q 1263 = 1 → ¬ m.v 239 ≤ m.v 175 → False := by
  intro h alt
  rw [perm573 m, perm572 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1917 (m : Model) : 1 < m.q 1263 → m.v 239 ≤ m.v 159 → False := by
  intro h alt
  rw [perm375 m, perm372 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1918 (m : Model) : m.q 1263 < 1 → m.v 159 ≤ m.v 239 → False := by
  intro h alt
  rw [perm372 m, perm375 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1921 (m : Model) : 1 < m.q 1263 → m.v 239 ≤ m.v 157 → False := by
  intro h alt
  rw [perm357 m, perm352 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1922 (m : Model) : m.q 1263 < 1 → m.v 157 ≤ m.v 239 → False := by
  intro h alt
  rw [perm352 m, perm357 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1924 (m : Model) : m.q 1263 = 1 → ¬ m.v 239 ≤ m.v 157 → False := by
  intro h alt
  rw [perm357 m, perm352 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1925 (m : Model) : 1 < m.q 1263 → m.v 175 ≤ m.v 159 → False := by
  intro h alt
  rw [perm275 m, perm273 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1926 (m : Model) : m.q 1263 < 1 → m.v 159 ≤ m.v 175 → False := by
  intro h alt
  rw [perm273 m, perm275 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1927 (m : Model) : m.q 1263 = 1 → ¬ m.v 159 ≤ m.v 175 → False := by
  intro h alt
  rw [perm273 m, perm275 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1928 (m : Model) : m.q 1263 = 1 → ¬ m.v 175 ≤ m.v 159 → False := by
  intro h alt
  rw [perm275 m, perm273 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1929 (m : Model) : 1 < m.q 1263 → m.v 175 ≤ m.v 157 → False := by
  intro h alt
  rw [perm257 m, perm253 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1932 (m : Model) : m.q 1263 = 1 → ¬ m.v 175 ≤ m.v 157 → False := by
  intro h alt
  rw [perm257 m, perm253 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1933 (m : Model) : 1 < m.q 1263 → m.v 159 ≤ m.v 157 → False := by
  intro h alt
  rw [perm237 m, perm235 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1934 (m : Model) : m.q 1263 < 1 → m.v 157 ≤ m.v 159 → False := by
  intro h alt
  rw [perm235 m, perm237 m] at alt
  change m.x 2 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1939 (m : Model) : 1 < m.q 1271 → m.q 1271 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1943 (m : Model) : 1 < m.q 1271 → m.v 247 ≤ m.v 183 → False := by
  intro h alt
  rw [perm673 m, perm672 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1947 (m : Model) : 1 < m.q 1271 → m.v 247 ≤ m.v 159 → False := by
  intro h alt
  rw [perm376 m, perm372 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1951 (m : Model) : 1 < m.q 1271 → m.v 247 ≤ m.v 158 → False := by
  intro h alt
  rw [perm367 m, perm362 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1955 (m : Model) : 1 < m.q 1271 → m.v 183 ≤ m.v 159 → False := by
  intro h alt
  rw [perm276 m, perm273 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1959 (m : Model) : 1 < m.q 1271 → m.v 183 ≤ m.v 158 → False := by
  intro h alt
  rw [perm267 m, perm263 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1963 (m : Model) : 1 < m.q 1271 → m.v 159 ≤ m.v 158 → False := by
  intro h alt
  rw [perm237 m, perm236 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1967 (m : Model) : ¬ 1 < m.q 1326 → ¬ m.q 1326 < 1 → ¬ m.q 1326 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1969 (m : Model) : 1 < m.q 1326 → m.q 1326 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1970 (m : Model) : m.q 1326 < 1 → m.q 1326 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1971 (m : Model) : ¬ m.q 1326 < 1 → ¬ 1 < m.q 1838 → False := by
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

theorem c1972 (m : Model) : 1 < m.q 1326 → ¬ 1 < m.q 1838 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c1975 (m : Model) : 1 < m.q 1326 → m.v 302 ≤ m.v 174 → False := by
  intro h alt
  rw [perm564 m, perm562 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1976 (m : Model) : m.q 1326 < 1 → m.v 174 ≤ m.v 302 → False := by
  intro h alt
  rw [perm562 m, perm564 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1979 (m : Model) : 1 < m.q 1326 → m.v 302 ≤ m.v 166 → False := by
  intro h alt
  rw [perm465 m, perm462 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1980 (m : Model) : m.q 1326 < 1 → m.v 166 ≤ m.v 302 → False := by
  intro h alt
  rw [perm462 m, perm465 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1983 (m : Model) : 1 < m.q 1326 → m.v 302 ≤ m.v 165 → False := by
  intro h alt
  rw [perm456 m, perm452 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1987 (m : Model) : 1 < m.q 1326 → m.v 174 ≤ m.v 166 → False := by
  intro h alt
  rw [perm265 m, perm264 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1988 (m : Model) : m.q 1326 < 1 → m.v 166 ≤ m.v 174 → False := by
  intro h alt
  rw [perm264 m, perm265 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1989 (m : Model) : m.q 1326 = 1 → ¬ m.v 166 ≤ m.v 174 → False := by
  intro h alt
  rw [perm264 m, perm265 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1991 (m : Model) : 1 < m.q 1326 → m.v 174 ≤ m.v 165 → False := by
  intro h alt
  rw [perm256 m, perm254 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1992 (m : Model) : m.q 1326 < 1 → m.v 165 ≤ m.v 174 → False := by
  intro h alt
  rw [perm254 m, perm256 m] at alt
  change m.x 2 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1995 (m : Model) : 1 < m.q 1326 → m.v 166 ≤ m.v 165 → False := by
  intro h alt
  rw [perm246 m, perm245 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2001 (m : Model) : 1 < m.q 1327 → m.q 1327 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2006 (m : Model) : 1 < m.q 1327 → ¬ 1 < m.q 1335 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c2007 (m : Model) : 1 < m.q 1327 → m.v 303 ≤ m.v 175 → False := by
  intro h alt
  rw [perm574 m, perm572 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2011 (m : Model) : 1 < m.q 1327 → m.v 303 ≤ m.v 167 → False := by
  intro h alt
  rw [perm475 m, perm472 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2015 (m : Model) : 1 < m.q 1327 → m.v 303 ≤ m.v 165 → False := by
  intro h alt
  rw [perm457 m, perm452 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2019 (m : Model) : 1 < m.q 1327 → m.v 175 ≤ m.v 167 → False := by
  intro h alt
  rw [perm275 m, perm274 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2023 (m : Model) : 1 < m.q 1327 → m.v 175 ≤ m.v 165 → False := by
  intro h alt
  rw [perm257 m, perm254 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2027 (m : Model) : 1 < m.q 1327 → m.v 167 ≤ m.v 165 → False := by
  intro h alt
  rw [perm247 m, perm245 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2033 (m : Model) : 1 < m.q 1335 → m.q 1335 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2039 (m : Model) : 1 < m.q 1335 → m.v 311 ≤ m.v 183 → False := by
  intro h alt
  rw [perm674 m, perm672 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2043 (m : Model) : 1 < m.q 1335 → m.v 311 ≤ m.v 167 → False := by
  intro h alt
  rw [perm476 m, perm472 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2047 (m : Model) : 1 < m.q 1335 → m.v 311 ≤ m.v 166 → False := by
  intro h alt
  rw [perm467 m, perm462 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.GPEight
