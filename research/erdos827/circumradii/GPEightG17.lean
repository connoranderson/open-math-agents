import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2051 (m : Model) : 1 < m.q 1335 → m.v 183 ≤ m.v 167 → False := by
  intro h alt
  rw [perm276 m, perm274 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2055 (m : Model) : 1 < m.q 1335 → m.v 183 ≤ m.v 166 → False := by
  intro h alt
  rw [perm267 m, perm264 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2059 (m : Model) : 1 < m.q 1335 → m.v 167 ≤ m.v 166 → False := by
  intro h alt
  rw [perm247 m, perm246 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2065 (m : Model) : 1 < m.q 1399 → m.q 1399 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2069 (m : Model) : 1 < m.q 1399 → m.v 375 ≤ m.v 183 → False := by
  intro h alt
  rw [perm675 m, perm672 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2077 (m : Model) : 1 < m.q 1399 → m.v 375 ≤ m.v 174 → False := by
  intro h alt
  rw [perm567 m, perm562 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2081 (m : Model) : 1 < m.q 1399 → m.v 183 ≤ m.v 175 → False := by
  intro h alt
  rw [perm276 m, perm275 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2085 (m : Model) : 1 < m.q 1399 → m.v 183 ≤ m.v 174 → False := by
  intro h alt
  rw [perm267 m, perm265 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2089 (m : Model) : 1 < m.q 1399 → m.v 175 ≤ m.v 174 → False := by
  intro h alt
  rw [perm257 m, perm256 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2093 (m : Model) : ¬ 1 < m.q 1838 → ¬ m.q 1838 < 1 → ¬ m.q 1838 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2095 (m : Model) : 1 < m.q 1838 → m.q 1838 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2097 (m : Model) : ¬ m.q 1838 < 1 → ¬ 1 < m.q 1839 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 3 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2099 (m : Model) : 1 < m.q 1838 → m.v 302 ≤ m.v 238 → False := by
  intro h alt
  rw [perm564 m, perm563 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2103 (m : Model) : 1 < m.q 1838 → m.v 302 ≤ m.v 230 → False := by
  intro h alt
  rw [perm465 m, perm463 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2107 (m : Model) : 1 < m.q 1838 → m.v 302 ≤ m.v 229 → False := by
  intro h alt
  rw [perm456 m, perm453 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2111 (m : Model) : 1 < m.q 1838 → m.v 238 ≤ m.v 230 → False := by
  intro h alt
  rw [perm365 m, perm364 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2115 (m : Model) : 1 < m.q 1838 → m.v 238 ≤ m.v 229 → False := by
  intro h alt
  rw [perm356 m, perm354 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2119 (m : Model) : 1 < m.q 1838 → m.v 230 ≤ m.v 229 → False := by
  intro h alt
  rw [perm346 m, perm345 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2122 (m : Model) : m.q 1838 = 1 → ¬ m.v 230 ≤ m.v 229 → False := by
  intro h alt
  rw [perm346 m, perm345 m] at alt
  change m.x 3 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2125 (m : Model) : 1 < m.q 1839 → m.q 1839 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2128 (m : Model) : 1 < m.q 1839 → ¬ 1 < m.q 1847 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c2129 (m : Model) : 1 < m.q 1839 → m.v 303 ≤ m.v 239 → False := by
  intro h alt
  rw [perm574 m, perm573 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2133 (m : Model) : 1 < m.q 1839 → m.v 303 ≤ m.v 231 → False := by
  intro h alt
  rw [perm475 m, perm473 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2137 (m : Model) : 1 < m.q 1839 → m.v 303 ≤ m.v 229 → False := by
  intro h alt
  rw [perm457 m, perm453 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2141 (m : Model) : 1 < m.q 1839 → m.v 239 ≤ m.v 231 → False := by
  intro h alt
  rw [perm375 m, perm374 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2145 (m : Model) : 1 < m.q 1839 → m.v 239 ≤ m.v 229 → False := by
  intro h alt
  rw [perm357 m, perm354 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2149 (m : Model) : 1 < m.q 1839 → m.v 231 ≤ m.v 229 → False := by
  intro h alt
  rw [perm347 m, perm345 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2155 (m : Model) : 1 < m.q 1847 → m.q 1847 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2158 (m : Model) : 1 < m.q 1847 → ¬ 1 < m.q 1911 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c2159 (m : Model) : 1 < m.q 1847 → m.v 311 ≤ m.v 247 → False := by
  intro h alt
  rw [perm674 m, perm673 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2163 (m : Model) : 1 < m.q 1847 → m.v 311 ≤ m.v 231 → False := by
  intro h alt
  rw [perm476 m, perm473 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2167 (m : Model) : 1 < m.q 1847 → m.v 311 ≤ m.v 230 → False := by
  intro h alt
  rw [perm467 m, perm463 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2171 (m : Model) : 1 < m.q 1847 → m.v 247 ≤ m.v 231 → False := by
  intro h alt
  rw [perm376 m, perm374 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2175 (m : Model) : 1 < m.q 1847 → m.v 247 ≤ m.v 230 → False := by
  intro h alt
  rw [perm367 m, perm364 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2179 (m : Model) : 1 < m.q 1847 → m.v 231 ≤ m.v 230 → False := by
  intro h alt
  rw [perm347 m, perm346 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2185 (m : Model) : 1 < m.q 1911 → m.q 1911 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2188 (m : Model) : 1 < m.q 1911 → ¬ 1 < m.q 2423 → False := by
  intro h n
  change ¬ 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c2189 (m : Model) : 1 < m.q 1911 → m.v 375 ≤ m.v 247 → False := by
  intro h alt
  rw [perm675 m, perm673 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2193 (m : Model) : 1 < m.q 1911 → m.v 375 ≤ m.v 239 → False := by
  intro h alt
  rw [perm576 m, perm573 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2197 (m : Model) : 1 < m.q 1911 → m.v 375 ≤ m.v 238 → False := by
  intro h alt
  rw [perm567 m, perm563 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2201 (m : Model) : 1 < m.q 1911 → m.v 247 ≤ m.v 239 → False := by
  intro h alt
  rw [perm376 m, perm375 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2205 (m : Model) : 1 < m.q 1911 → m.v 247 ≤ m.v 238 → False := by
  intro h alt
  rw [perm367 m, perm365 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2209 (m : Model) : 1 < m.q 1911 → m.v 239 ≤ m.v 238 → False := by
  intro h alt
  rw [perm357 m, perm356 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2215 (m : Model) : 1 < m.q 2423 → m.q 2423 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2217 (m : Model) : 1 < m.q 2423 → m.v 375 ≤ m.v 311 → False := by
  intro h alt
  rw [perm675 m, perm674 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2221 (m : Model) : 1 < m.q 2423 → m.v 375 ≤ m.v 303 → False := by
  intro h alt
  rw [perm576 m, perm574 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2229 (m : Model) : 1 < m.q 2423 → m.v 311 ≤ m.v 303 → False := by
  intro h alt
  rw [perm476 m, perm475 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2237 (m : Model) : 1 < m.q 2423 → m.v 303 ≤ m.v 302 → False := by
  intro h alt
  rw [perm457 m, perm456 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2241 (m : Model) : ¬ m.q 83 = 1 → ¬ m.q 84 = 1 → ¬ m.q 85 = 1 → ¬ m.q 86 = 1 → ¬ m.q 87 = 1 → ¬ m.q 92 = 1 → ¬ m.q 93 = 1 → ¬ m.q 94 = 1 → ¬ m.q 95 = 1 → ¬ m.q 101 = 1 → ¬ m.q 102 = 1 → ¬ m.q 103 = 1 → ¬ m.q 110 = 1 → ¬ m.q 111 = 1 → ¬ m.q 119 = 1 → ¬ m.q 156 = 1 → ¬ m.q 157 = 1 → ¬ m.q 158 = 1 → ¬ m.q 159 = 1 → ¬ m.q 165 = 1 → ¬ m.q 166 = 1 → ¬ m.q 167 = 1 → ¬ m.q 174 = 1 → ¬ m.q 175 = 1 → ¬ m.q 183 = 1 → ¬ m.q 229 = 1 → ¬ m.q 230 = 1 → ¬ m.q 231 = 1 → ¬ m.q 238 = 1 → ¬ m.q 239 = 1 → ¬ m.q 247 = 1 → ¬ m.q 302 = 1 → ¬ m.q 303 = 1 → ¬ m.q 311 = 1 → ¬ m.q 375 = 1 → ¬ m.q 668 = 1 → ¬ m.q 669 = 1 → ¬ m.q 670 = 1 → ¬ m.q 671 = 1 → ¬ m.q 677 = 1 → ¬ m.q 678 = 1 → ¬ m.q 679 = 1 → ¬ m.q 686 = 1 → ¬ m.q 687 = 1 → ¬ m.q 695 = 1 → ¬ m.q 741 = 1 → ¬ m.q 742 = 1 → ¬ m.q 743 = 1 → ¬ m.q 750 = 1 → ¬ m.q 751 = 1 → ¬ m.q 759 = 1 → ¬ m.q 814 = 1 → ¬ m.q 815 = 1 → ¬ m.q 823 = 1 → ¬ m.q 887 = 1 → ¬ m.q 1253 = 1 → ¬ m.q 1254 = 1 → ¬ m.q 1255 = 1 → ¬ m.q 1262 = 1 → ¬ m.q 1263 = 1 → ¬ m.q 1271 = 1 → ¬ m.q 1326 = 1 → ¬ m.q 1327 = 1 → ¬ m.q 1335 = 1 → ¬ m.q 1399 = 1 → ¬ m.q 1838 = 1 → ¬ m.q 1839 = 1 → ¬ m.q 1847 = 1 → ¬ m.q 1911 = 1 → ¬ m.q 2423 = 1 → False := by
  exact unit_required m

theorem c2243 (m : Model) : m.q 1838 < 1 → False := by
  intro h
  let v : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inr h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c2250 (m : Model) : 1 < m.q 84 → False := by
  intro h
  let v : Fin 7 → Fin 8 := ![0, 1, 2, 4, 5, 6, 7]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c2252 (m : Model) : 1 < m.q 92 → False := by
  intro h
  let v : Fin 7 → Fin 8 := ![0, 1, 3, 4, 5, 6, 7]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c2254 (m : Model) : 1 < m.q 156 → False := by
  intro h
  let v : Fin 7 → Fin 8 := ![0, 2, 3, 4, 5, 6, 7]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c2256 (m : Model) : 1 < m.q 668 → False := by
  intro h
  let v : Fin 7 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c2478 (m : Model) : m.q 119 = 1 → m.q 231 = 1 → m.q 742 = 1 → False := by
  intro e0 e1 e2
  apply m.no
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at e0
  have w0 : (m.x 0 * m.x 7)*(m.x 1 * m.x 6) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e0
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at e1
  have w1 : (m.x 0 * m.x 7)*(m.x 3 * m.x 4) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e1
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at e2
  have w2 : (m.x 1 * m.x 6)*(m.x 3 * m.x 4) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e2
  have h := three_units (mul_pos (m.hp 0) (m.hp 7)) (mul_pos (m.hp 1) (m.hp 6)) w0 w1 w2
  exact Or.inl h

theorem c2547 (m : Model) : m.q 175 = 1 → m.q 231 = 1 → m.q 1253 = 1 → False := by
  intro e0 e1 e2
  apply m.no
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at e0
  have w0 : (m.x 0 * m.x 7)*(m.x 2 * m.x 5) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e0
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at e1
  have w1 : (m.x 0 * m.x 7)*(m.x 3 * m.x 4) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e1
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at e2
  have w2 : (m.x 2 * m.x 5)*(m.x 3 * m.x 4) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e2
  have h := three_units (mul_pos (m.hp 0) (m.hp 7)) (mul_pos (m.hp 2) (m.hp 5)) w0 w1 w2
  exact Or.inr (Or.inl h)

theorem c2631 (m : Model) : m.q 686 = 1 → m.q 742 = 1 → m.q 1253 = 1 → False := by
  intro e0 e1 e2
  apply m.no
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at e0
  have w0 : (m.x 1 * m.x 6)*(m.x 2 * m.x 5) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e0
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at e1
  have w1 : (m.x 1 * m.x 6)*(m.x 3 * m.x 4) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e1
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at e2
  have w2 : (m.x 2 * m.x 5)*(m.x 3 * m.x 4) = 1 := by simpa only [mul_comm,mul_left_comm,mul_assoc] using e2
  have h := three_units (mul_pos (m.hp 1) (m.hp 6)) (mul_pos (m.hp 2) (m.hp 5)) w0 w1 w2
  exact Or.inr (Or.inr h)

theorem c2687 (m : Model) : m.v 13 = m.v 157 → m.v 159 ≤ m.v 15 → False := by
  intro e alt
  rw [perm501 m, perm523 m] at e
  rw [perm723 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2692 (m : Model) : m.v 14 = m.v 158 → m.v 159 ≤ m.v 15 → False := by
  intro e alt
  rw [perm601 m, perm623 m] at e
  rw [perm723 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2713 (m : Model) : m.v 21 = m.v 93 → m.v 95 ≤ m.v 23 → False := by
  intro e alt
  rw [perm502 m, perm513 m] at e
  rw [perm713 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2718 (m : Model) : m.v 22 = m.v 94 → m.v 95 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm613 m] at e
  rw [perm713 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2740 (m : Model) : m.v 29 = m.v 85 → m.outer 83 → m.v 84 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2741 (m : Model) : m.v 29 = m.v 85 → ¬ m.outer 83 → m.v 28 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2742 (m : Model) : m.v 29 = m.v 85 → m.outer 83 → m.v 30 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm603 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2743 (m : Model) : m.v 29 = m.v 85 → ¬ m.outer 83 → m.v 86 ≤ m.v 30 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm612 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2744 (m : Model) : m.v 29 = m.v 85 → m.outer 83 → m.v 31 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm703 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2748 (m : Model) : m.v 30 = m.v 86 → m.outer 83 → m.v 84 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2749 (m : Model) : m.v 30 = m.v 86 → ¬ m.outer 83 → m.v 28 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2750 (m : Model) : m.v 30 = m.v 86 → m.outer 83 → m.v 85 ≤ m.v 29 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm512 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2752 (m : Model) : m.v 30 = m.v 86 → m.outer 83 → m.v 31 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm703 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt


end RectangularCircumradii.Signed.GPEight
