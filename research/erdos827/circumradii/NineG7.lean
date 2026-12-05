import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2052 (m : Model) : m.q 933 < 1 → m.v 105 ≤ m.v 204 → False := by
  intro h alt
  rw [perm261 m, perm264 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2055 (m : Model) : 1 < m.q 933 → m.v 204 ≤ m.v 103 → False := by
  intro h alt
  rw [perm246 m, perm241 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2056 (m : Model) : m.q 933 < 1 → m.v 103 ≤ m.v 204 → False := by
  intro h alt
  rw [perm241 m, perm246 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2059 (m : Model) : 1 < m.q 933 → m.v 123 ≤ m.v 105 → False := by
  intro h alt
  rw [perm164 m, perm162 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2060 (m : Model) : m.q 933 < 1 → m.v 105 ≤ m.v 123 → False := by
  intro h alt
  rw [perm162 m, perm164 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2063 (m : Model) : 1 < m.q 933 → m.v 123 ≤ m.v 103 → False := by
  intro h alt
  rw [perm146 m, perm142 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2064 (m : Model) : m.q 933 < 1 → m.v 103 ≤ m.v 123 → False := by
  intro h alt
  rw [perm142 m, perm146 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2067 (m : Model) : 1 < m.q 933 → m.v 105 ≤ m.v 103 → False := by
  intro h alt
  rw [perm126 m, perm124 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2068 (m : Model) : m.q 933 < 1 → m.v 103 ≤ m.v 105 → False := by
  intro h alt
  rw [perm124 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2069 (m : Model) : m.q 933 = 1 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro h alt
  rw [perm124 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2079 (m : Model) : ¬ m.q 934 < 1 → ¬ 1 < m.q 935 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2080 (m : Model) : 1 < m.q 934 → ¬ 1 < m.q 935 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (7 : Fin 9) ≤ 8))

theorem c2082 (m : Model) : m.q 934 < 1 → m.v 124 ≤ m.v 205 → False := by
  intro h alt
  rw [perm471 m, perm472 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2102 (m : Model) : m.q 934 < 1 → m.v 103 ≤ m.v 106 → False := by
  intro h alt
  rw [perm124 m, perm127 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2107 (m : Model) : 1 < m.q 935 → m.q 935 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2108 (m : Model) : m.q 935 < 1 → m.q 935 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2109 (m : Model) : ¬ m.q 935 < 1 → ¬ 1 < m.q 1016 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2110 (m : Model) : 1 < m.q 935 → ¬ 1 < m.q 1016 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c2114 (m : Model) : m.q 935 < 1 → m.v 125 ≤ m.v 206 → False := by
  intro h alt
  rw [perm481 m, perm482 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2118 (m : Model) : m.q 935 < 1 → m.v 107 ≤ m.v 206 → False := by
  intro h alt
  rw [perm281 m, perm284 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2122 (m : Model) : m.q 935 < 1 → m.v 103 ≤ m.v 206 → False := by
  intro h alt
  rw [perm241 m, perm248 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2126 (m : Model) : m.q 935 < 1 → m.v 107 ≤ m.v 125 → False := by
  intro h alt
  rw [perm182 m, perm184 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2130 (m : Model) : m.q 935 < 1 → m.v 103 ≤ m.v 125 → False := by
  intro h alt
  rw [perm142 m, perm148 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2134 (m : Model) : m.q 935 < 1 → m.v 103 ≤ m.v 107 → False := by
  intro h alt
  rw [perm124 m, perm128 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2137 (m : Model) : ¬ 1 < m.q 942 → ¬ m.q 942 < 1 → ¬ m.q 942 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2140 (m : Model) : m.q 942 < 1 → m.q 942 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2141 (m : Model) : ¬ m.q 942 < 1 → ¬ 1 < m.q 1023 → False := by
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

theorem c2142 (m : Model) : 1 < m.q 942 → ¬ 1 < m.q 1023 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c2143 (m : Model) : ¬ m.q 942 < 1 → ¬ 1 < m.q 943 → False := by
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

theorem c2146 (m : Model) : m.q 942 < 1 → m.v 132 ≤ m.v 213 → False := by
  intro h alt
  rw [perm561 m, perm562 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2150 (m : Model) : m.q 942 < 1 → m.v 105 ≤ m.v 213 → False := by
  intro h alt
  rw [perm261 m, perm265 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2155 (m : Model) : m.q 942 = 1 → ¬ m.v 104 ≤ m.v 213 → False := by
  intro h alt
  rw [perm251 m, perm256 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2157 (m : Model) : 1 < m.q 942 → m.v 132 ≤ m.v 105 → False := by
  intro h alt
  rw [perm165 m, perm162 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2158 (m : Model) : m.q 942 < 1 → m.v 105 ≤ m.v 132 → False := by
  intro h alt
  rw [perm162 m, perm165 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2159 (m : Model) : m.q 942 = 1 → ¬ m.v 105 ≤ m.v 132 → False := by
  intro h alt
  rw [perm162 m, perm165 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2163 (m : Model) : m.q 942 = 1 → ¬ m.v 104 ≤ m.v 132 → False := by
  intro h alt
  rw [perm152 m, perm156 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2165 (m : Model) : 1 < m.q 942 → m.v 105 ≤ m.v 104 → False := by
  intro h alt
  rw [perm126 m, perm125 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2166 (m : Model) : m.q 942 < 1 → m.v 104 ≤ m.v 105 → False := by
  intro h alt
  rw [perm125 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2167 (m : Model) : m.q 942 = 1 → ¬ m.v 104 ≤ m.v 105 → False := by
  intro h alt
  rw [perm125 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2168 (m : Model) : m.q 942 = 1 → ¬ m.v 105 ≤ m.v 104 → False := by
  intro h alt
  rw [perm126 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2172 (m : Model) : m.q 943 < 1 → m.q 943 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2177 (m : Model) : ¬ m.q 943 < 1 → ¬ 1 < m.q 944 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2178 (m : Model) : 1 < m.q 943 → ¬ 1 < m.q 944 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c2180 (m : Model) : m.q 943 < 1 → m.v 133 ≤ m.v 214 → False := by
  intro h alt
  rw [perm571 m, perm572 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2184 (m : Model) : m.q 943 < 1 → m.v 106 ≤ m.v 214 → False := by
  intro h alt
  rw [perm271 m, perm275 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2191 (m : Model) : 1 < m.q 943 → m.v 133 ≤ m.v 106 → False := by
  intro h alt
  rw [perm175 m, perm172 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2203 (m : Model) : ¬ 1 < m.q 944 → ¬ m.q 944 < 1 → ¬ m.q 944 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2207 (m : Model) : ¬ m.q 944 < 1 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2208 (m : Model) : 1 < m.q 944 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (8 : Fin 9) ≤ 8))

theorem c2212 (m : Model) : m.q 944 < 1 → m.v 134 ≤ m.v 215 → False := by
  intro h alt
  rw [perm581 m, perm582 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 8) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2223 (m : Model) : 1 < m.q 944 → m.v 134 ≤ m.v 107 → False := by
  intro h alt
  rw [perm185 m, perm182 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2224 (m : Model) : m.q 944 < 1 → m.v 107 ≤ m.v 134 → False := by
  intro h alt
  rw [perm182 m, perm185 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2225 (m : Model) : m.q 944 = 1 → ¬ m.v 107 ≤ m.v 134 → False := by
  intro h alt
  rw [perm182 m, perm185 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 8) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2232 (m : Model) : m.q 944 < 1 → m.v 104 ≤ m.v 107 → False := by
  intro h alt
  rw [perm125 m, perm128 m] at alt
  change m.x 1 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2332 (m : Model) : m.q 1013 < 1 → m.q 1013 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2333 (m : Model) : ¬ m.q 1013 < 1 → ¬ 1 < m.q 1742 → False := by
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

theorem c2338 (m : Model) : m.q 1013 < 1 → m.v 122 ≤ m.v 284 → False := by
  intro h alt
  rw [perm451 m, perm453 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2342 (m : Model) : m.q 1013 < 1 → m.v 113 ≤ m.v 284 → False := by
  intro h alt
  rw [perm351 m, perm354 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2346 (m : Model) : m.q 1013 < 1 → m.v 112 ≤ m.v 284 → False := by
  intro h alt
  rw [perm341 m, perm345 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2350 (m : Model) : m.q 1013 < 1 → m.v 113 ≤ m.v 122 → False := by
  intro h alt
  rw [perm153 m, perm154 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2354 (m : Model) : m.q 1013 < 1 → m.v 112 ≤ m.v 122 → False := by
  intro h alt
  rw [perm143 m, perm145 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2358 (m : Model) : m.q 1013 < 1 → m.v 112 ≤ m.v 113 → False := by
  intro h alt
  rw [perm134 m, perm135 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2361 (m : Model) : ¬ 1 < m.q 1014 → ¬ m.q 1014 < 1 → ¬ m.q 1014 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2363 (m : Model) : 1 < m.q 1014 → m.q 1014 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2364 (m : Model) : m.q 1014 < 1 → m.q 1014 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2366 (m : Model) : 1 < m.q 1014 → ¬ 1 < m.q 1743 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6))

theorem c2367 (m : Model) : ¬ m.q 1014 < 1 → ¬ 1 < m.q 1023 → False := by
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

theorem c2368 (m : Model) : 1 < m.q 1014 → ¬ 1 < m.q 1023 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c2369 (m : Model) : ¬ m.q 1014 < 1 → ¬ 1 < m.q 1015 → False := by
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

theorem c2370 (m : Model) : 1 < m.q 1014 → ¬ 1 < m.q 1015 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 7))


end RectangularCircumradii.Signed.Nine
