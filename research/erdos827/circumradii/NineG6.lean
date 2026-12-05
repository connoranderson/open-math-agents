import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1768 (m : Model) : m.q 467 < 1 → m.v 53 ≤ m.v 467 → False := by
  intro h alt
  rw [perm580 m, perm586 m] at alt
  change m.x 0 * m.x 5 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1772 (m : Model) : m.q 467 < 1 → m.v 51 ≤ m.v 467 → False := by
  intro h alt
  rw [perm560 m, perm568 m] at alt
  change m.x 0 * m.x 5 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1774 (m : Model) : m.q 467 = 1 → ¬ m.v 467 ≤ m.v 51 → False := by
  intro h alt
  rw [perm568 m, perm560 m] at alt
  change m.x 0 * m.x 5 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1775 (m : Model) : 1 < m.q 467 → m.v 62 ≤ m.v 53 → False := by
  intro h alt
  rw [perm086 m, perm085 m] at alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 8) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1852 (m : Model) : m.q 922 < 1 → m.q 922 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1853 (m : Model) : ¬ m.q 922 < 1 → ¬ 1 < m.q 923 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 5 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1856 (m : Model) : m.q 922 < 1 → m.v 112 ≤ m.v 193 → False := by
  intro h alt
  rw [perm341 m, perm342 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1860 (m : Model) : m.q 922 < 1 → m.v 103 ≤ m.v 193 → False := by
  intro h alt
  rw [perm241 m, perm243 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1864 (m : Model) : m.q 922 < 1 → m.v 102 ≤ m.v 193 → False := by
  intro h alt
  rw [perm231 m, perm234 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1868 (m : Model) : m.q 922 < 1 → m.v 103 ≤ m.v 112 → False := by
  intro h alt
  rw [perm142 m, perm143 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1872 (m : Model) : m.q 922 < 1 → m.v 102 ≤ m.v 112 → False := by
  intro h alt
  rw [perm132 m, perm134 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1876 (m : Model) : m.q 922 < 1 → m.v 102 ≤ m.v 103 → False := by
  intro h alt
  rw [perm123 m, perm124 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1882 (m : Model) : m.q 923 < 1 → m.q 923 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1883 (m : Model) : ¬ m.q 923 < 1 → ¬ 1 < m.q 932 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1888 (m : Model) : m.q 923 < 1 → m.v 113 ≤ m.v 194 → False := by
  intro h alt
  rw [perm351 m, perm352 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1892 (m : Model) : m.q 923 < 1 → m.v 104 ≤ m.v 194 → False := by
  intro h alt
  rw [perm251 m, perm253 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1896 (m : Model) : m.q 923 < 1 → m.v 102 ≤ m.v 194 → False := by
  intro h alt
  rw [perm231 m, perm235 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1900 (m : Model) : m.q 923 < 1 → m.v 104 ≤ m.v 113 → False := by
  intro h alt
  rw [perm152 m, perm153 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1904 (m : Model) : m.q 923 < 1 → m.v 102 ≤ m.v 113 → False := by
  intro h alt
  rw [perm132 m, perm135 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1908 (m : Model) : m.q 923 < 1 → m.v 102 ≤ m.v 104 → False := by
  intro h alt
  rw [perm123 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1911 (m : Model) : ¬ 1 < m.q 924 → ¬ m.q 924 < 1 → ¬ m.q 924 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1914 (m : Model) : m.q 924 < 1 → m.q 924 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1915 (m : Model) : ¬ m.q 924 < 1 → ¬ 1 < m.q 933 → False := by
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

theorem c1917 (m : Model) : ¬ m.q 924 < 1 → ¬ 1 < m.q 925 → False := by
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

theorem c1920 (m : Model) : m.q 924 < 1 → m.v 114 ≤ m.v 195 → False := by
  intro h alt
  rw [perm361 m, perm362 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1924 (m : Model) : m.q 924 < 1 → m.v 105 ≤ m.v 195 → False := by
  intro h alt
  rw [perm261 m, perm263 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1927 (m : Model) : 1 < m.q 924 → m.v 195 ≤ m.v 102 → False := by
  intro h alt
  rw [perm236 m, perm231 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1931 (m : Model) : 1 < m.q 924 → m.v 114 ≤ m.v 105 → False := by
  intro h alt
  rw [perm163 m, perm162 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1932 (m : Model) : m.q 924 < 1 → m.v 105 ≤ m.v 114 → False := by
  intro h alt
  rw [perm162 m, perm163 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1934 (m : Model) : m.q 924 = 1 → ¬ m.v 114 ≤ m.v 105 → False := by
  intro h alt
  rw [perm163 m, perm162 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1935 (m : Model) : 1 < m.q 924 → m.v 114 ≤ m.v 102 → False := by
  intro h alt
  rw [perm136 m, perm132 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1937 (m : Model) : m.q 924 = 1 → ¬ m.v 102 ≤ m.v 114 → False := by
  intro h alt
  rw [perm132 m, perm136 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1939 (m : Model) : 1 < m.q 924 → m.v 105 ≤ m.v 102 → False := by
  intro h alt
  rw [perm126 m, perm123 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1941 (m : Model) : m.q 924 = 1 → ¬ m.v 102 ≤ m.v 105 → False := by
  intro h alt
  rw [perm123 m, perm126 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1946 (m : Model) : m.q 925 < 1 → m.q 925 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1949 (m : Model) : ¬ m.q 925 < 1 → ¬ 1 < m.q 926 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1950 (m : Model) : 1 < m.q 925 → ¬ 1 < m.q 926 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (7 : Fin 9) ≤ 8))

theorem c1952 (m : Model) : m.q 925 < 1 → m.v 115 ≤ m.v 196 → False := by
  intro h alt
  rw [perm371 m, perm372 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1956 (m : Model) : m.q 925 < 1 → m.v 106 ≤ m.v 196 → False := by
  intro h alt
  rw [perm271 m, perm273 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1969 (m : Model) : m.q 925 = 1 → ¬ m.v 102 ≤ m.v 115 → False := by
  intro h alt
  rw [perm132 m, perm137 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1977 (m : Model) : 1 < m.q 926 → m.q 926 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1978 (m : Model) : m.q 926 < 1 → m.q 926 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1979 (m : Model) : ¬ m.q 926 < 1 → ¬ 1 < m.q 935 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1980 (m : Model) : 1 < m.q 926 → ¬ 1 < m.q 935 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c1982 (m : Model) : m.q 926 < 1 → m.v 116 ≤ m.v 197 → False := by
  intro h alt
  rw [perm381 m, perm382 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1986 (m : Model) : m.q 926 < 1 → m.v 107 ≤ m.v 197 → False := by
  intro h alt
  rw [perm281 m, perm283 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1989 (m : Model) : 1 < m.q 926 → m.v 197 ≤ m.v 102 → False := by
  intro h alt
  rw [perm238 m, perm231 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1990 (m : Model) : m.q 926 < 1 → m.v 102 ≤ m.v 197 → False := by
  intro h alt
  rw [perm231 m, perm238 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1994 (m : Model) : m.q 926 < 1 → m.v 107 ≤ m.v 116 → False := by
  intro h alt
  rw [perm182 m, perm183 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1997 (m : Model) : 1 < m.q 926 → m.v 116 ≤ m.v 102 → False := by
  intro h alt
  rw [perm138 m, perm132 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1998 (m : Model) : m.q 926 < 1 → m.v 102 ≤ m.v 116 → False := by
  intro h alt
  rw [perm132 m, perm138 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1999 (m : Model) : m.q 926 = 1 → ¬ m.v 102 ≤ m.v 116 → False := by
  intro h alt
  rw [perm132 m, perm138 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2001 (m : Model) : 1 < m.q 926 → m.v 107 ≤ m.v 102 → False := by
  intro h alt
  rw [perm128 m, perm123 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 3 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2008 (m : Model) : m.q 932 < 1 → m.q 932 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2009 (m : Model) : ¬ m.q 932 < 1 → ¬ 1 < m.q 1013 → False := by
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

theorem c2014 (m : Model) : m.q 932 < 1 → m.v 122 ≤ m.v 203 → False := by
  intro h alt
  rw [perm451 m, perm452 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2022 (m : Model) : m.q 932 < 1 → m.v 103 ≤ m.v 203 → False := by
  intro h alt
  rw [perm241 m, perm245 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2030 (m : Model) : m.q 932 < 1 → m.v 103 ≤ m.v 122 → False := by
  intro h alt
  rw [perm142 m, perm145 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2034 (m : Model) : m.q 932 < 1 → m.v 103 ≤ m.v 104 → False := by
  intro h alt
  rw [perm124 m, perm125 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2037 (m : Model) : ¬ 1 < m.q 933 → ¬ m.q 933 < 1 → ¬ m.q 933 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2039 (m : Model) : 1 < m.q 933 → m.q 933 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2040 (m : Model) : m.q 933 < 1 → m.q 933 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2041 (m : Model) : ¬ m.q 933 < 1 → ¬ 1 < m.q 1014 → False := by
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

theorem c2042 (m : Model) : 1 < m.q 933 → ¬ 1 < m.q 1014 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6))

theorem c2043 (m : Model) : ¬ m.q 933 < 1 → ¬ 1 < m.q 942 → False := by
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

theorem c2044 (m : Model) : 1 < m.q 933 → ¬ 1 < m.q 942 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c2046 (m : Model) : 1 < m.q 933 → ¬ 1 < m.q 934 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 7))

theorem c2047 (m : Model) : 1 < m.q 933 → m.v 204 ≤ m.v 123 → False := by
  intro h alt
  rw [perm462 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2048 (m : Model) : m.q 933 < 1 → m.v 123 ≤ m.v 204 → False := by
  intro h alt
  rw [perm461 m, perm462 m] at alt
  change m.x 1 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2051 (m : Model) : 1 < m.q 933 → m.v 204 ≤ m.v 105 → False := by
  intro h alt
  rw [perm264 m, perm261 m] at alt
  change 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
