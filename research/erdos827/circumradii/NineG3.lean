import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c958 (m : Model) : 1 < m.q 206 → ¬ 1 < m.q 287 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (2 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c962 (m : Model) : m.q 206 < 1 → m.v 44 ≤ m.v 206 → False := by
  intro h alt
  rw [perm480 m, perm482 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c966 (m : Model) : m.q 206 < 1 → m.v 26 ≤ m.v 206 → False := by
  intro h alt
  rw [perm280 m, perm284 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 8) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c974 (m : Model) : m.q 206 < 1 → m.v 26 ≤ m.v 44 → False := by
  intro h alt
  rw [perm082 m, perm084 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c982 (m : Model) : m.q 206 < 1 → m.v 22 ≤ m.v 26 → False := by
  intro h alt
  rw [perm024 m, perm028 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c985 (m : Model) : ¬ 1 < m.q 213 → ¬ m.q 213 < 1 → ¬ m.q 213 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c988 (m : Model) : m.q 213 < 1 → m.q 213 = 1 → False := by
  intro h g
  exact h.ne g

theorem c989 (m : Model) : ¬ m.q 213 < 1 → ¬ 1 < m.q 942 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c990 (m : Model) : 1 < m.q 213 → ¬ 1 < m.q 942 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c991 (m : Model) : ¬ m.q 213 < 1 → ¬ 1 < m.q 294 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c992 (m : Model) : 1 < m.q 213 → ¬ 1 < m.q 294 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (2 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c993 (m : Model) : ¬ m.q 213 < 1 → ¬ 1 < m.q 214 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c996 (m : Model) : m.q 213 < 1 → m.v 51 ≤ m.v 213 → False := by
  intro h alt
  rw [perm560 m, perm562 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1000 (m : Model) : m.q 213 < 1 → m.v 24 ≤ m.v 213 → False := by
  intro h alt
  rw [perm260 m, perm265 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1004 (m : Model) : m.q 213 < 1 → m.v 23 ≤ m.v 213 → False := by
  intro h alt
  rw [perm250 m, perm256 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1005 (m : Model) : m.q 213 = 1 → ¬ m.v 23 ≤ m.v 213 → False := by
  intro h alt
  rw [perm250 m, perm256 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1008 (m : Model) : m.q 213 < 1 → m.v 24 ≤ m.v 51 → False := by
  intro h alt
  rw [perm062 m, perm065 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1011 (m : Model) : 1 < m.q 213 → m.v 51 ≤ m.v 23 → False := by
  intro h alt
  rw [perm056 m, perm052 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1012 (m : Model) : m.q 213 < 1 → m.v 23 ≤ m.v 51 → False := by
  intro h alt
  rw [perm052 m, perm056 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1013 (m : Model) : m.q 213 = 1 → ¬ m.v 23 ≤ m.v 51 → False := by
  intro h alt
  rw [perm052 m, perm056 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1015 (m : Model) : 1 < m.q 213 → m.v 24 ≤ m.v 23 → False := by
  intro h alt
  rw [perm026 m, perm025 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1016 (m : Model) : m.q 213 < 1 → m.v 23 ≤ m.v 24 → False := by
  intro h alt
  rw [perm025 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1017 (m : Model) : m.q 213 = 1 → ¬ m.v 23 ≤ m.v 24 → False := by
  intro h alt
  rw [perm025 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1022 (m : Model) : m.q 214 < 1 → m.q 214 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1023 (m : Model) : ¬ m.q 214 < 1 → ¬ 1 < m.q 943 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1025 (m : Model) : ¬ m.q 214 < 1 → ¬ 1 < m.q 295 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1027 (m : Model) : ¬ m.q 214 < 1 → ¬ 1 < m.q 223 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1029 (m : Model) : ¬ m.q 214 < 1 → ¬ 1 < m.q 215 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1030 (m : Model) : 1 < m.q 214 → ¬ 1 < m.q 215 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (2 : Fin 9) ≤ 2) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c1036 (m : Model) : m.q 214 < 1 → m.v 25 ≤ m.v 214 → False := by
  intro h alt
  rw [perm270 m, perm275 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1052 (m : Model) : m.q 214 < 1 → m.v 23 ≤ m.v 25 → False := by
  intro h alt
  rw [perm025 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1058 (m : Model) : m.q 215 < 1 → m.q 215 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1059 (m : Model) : ¬ m.q 215 < 1 → ¬ 1 < m.q 944 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1061 (m : Model) : ¬ m.q 215 < 1 → ¬ 1 < m.q 296 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1062 (m : Model) : 1 < m.q 215 → ¬ 1 < m.q 296 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (2 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (8 : Fin 9) ≤ 8))

theorem c1066 (m : Model) : m.q 215 < 1 → m.v 53 ≤ m.v 215 → False := by
  intro h alt
  rw [perm580 m, perm582 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 8) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1070 (m : Model) : m.q 215 < 1 → m.v 26 ≤ m.v 215 → False := by
  intro h alt
  rw [perm280 m, perm285 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 8) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1078 (m : Model) : m.q 215 < 1 → m.v 26 ≤ m.v 53 → False := by
  intro h alt
  rw [perm082 m, perm085 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1085 (m : Model) : 1 < m.q 215 → m.v 26 ≤ m.v 23 → False := by
  intro h alt
  rw [perm028 m, perm025 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1086 (m : Model) : m.q 215 < 1 → m.v 23 ≤ m.v 26 → False := by
  intro h alt
  rw [perm025 m, perm028 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1111 (m : Model) : 1 < m.q 223 → m.v 61 ≤ m.v 25 → False := by
  intro h alt
  rw [perm076 m, perm072 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1123 (m : Model) : ¬ 1 < m.q 224 → ¬ m.q 224 < 1 → ¬ m.q 224 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1131 (m : Model) : ¬ m.q 224 < 1 → ¬ 1 < m.q 233 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 7 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1137 (m : Model) : 1 < m.q 224 → m.v 224 ≤ m.v 26 → False := by
  intro h alt
  rw [perm286 m, perm280 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 8) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1139 (m : Model) : m.q 224 = 1 → ¬ m.v 26 ≤ m.v 224 → False := by
  intro h alt
  rw [perm280 m, perm286 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 8) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1153 (m : Model) : 1 < m.q 224 → m.v 26 ≤ m.v 24 → False := by
  intro h alt
  rw [perm028 m, perm026 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1154 (m : Model) : m.q 224 < 1 → m.v 24 ≤ m.v 26 → False := by
  intro h alt
  rw [perm026 m, perm028 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1156 (m : Model) : m.q 224 = 1 → ¬ m.v 26 ≤ m.v 24 → False := by
  intro h alt
  rw [perm028 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1185 (m : Model) : 1 < m.q 233 → m.v 26 ≤ m.v 25 → False := by
  intro h alt
  rw [perm028 m, perm027 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1192 (m : Model) : m.q 284 < 1 → m.q 284 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1193 (m : Model) : ¬ m.q 284 < 1 → ¬ 1 < m.q 1013 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1202 (m : Model) : m.q 284 < 1 → m.v 32 ≤ m.v 284 → False := by
  intro h alt
  rw [perm350 m, perm354 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1206 (m : Model) : m.q 284 < 1 → m.v 31 ≤ m.v 284 → False := by
  intro h alt
  rw [perm340 m, perm345 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1210 (m : Model) : m.q 284 < 1 → m.v 32 ≤ m.v 41 → False := by
  intro h alt
  rw [perm053 m, perm054 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1214 (m : Model) : m.q 284 < 1 → m.v 31 ≤ m.v 41 → False := by
  intro h alt
  rw [perm043 m, perm045 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1218 (m : Model) : m.q 284 < 1 → m.v 31 ≤ m.v 32 → False := by
  intro h alt
  rw [perm034 m, perm035 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1221 (m : Model) : ¬ 1 < m.q 285 → ¬ m.q 285 < 1 → ¬ m.q 285 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1224 (m : Model) : m.q 285 < 1 → m.q 285 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1225 (m : Model) : ¬ m.q 285 < 1 → ¬ 1 < m.q 1014 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1226 (m : Model) : 1 < m.q 285 → ¬ 1 < m.q 1014 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6))

theorem c1227 (m : Model) : ¬ m.q 285 < 1 → ¬ 1 < m.q 294 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1229 (m : Model) : ¬ m.q 285 < 1 → ¬ 1 < m.q 286 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1231 (m : Model) : 1 < m.q 285 → m.v 285 ≤ m.v 42 → False := by
  intro h alt
  rw [perm463 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1232 (m : Model) : m.q 285 < 1 → m.v 42 ≤ m.v 285 → False := by
  intro h alt
  rw [perm460 m, perm463 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1236 (m : Model) : m.q 285 < 1 → m.v 33 ≤ m.v 285 → False := by
  intro h alt
  rw [perm360 m, perm364 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1239 (m : Model) : 1 < m.q 285 → m.v 285 ≤ m.v 31 → False := by
  intro h alt
  rw [perm346 m, perm340 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1240 (m : Model) : m.q 285 < 1 → m.v 31 ≤ m.v 285 → False := by
  intro h alt
  rw [perm340 m, perm346 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1243 (m : Model) : 1 < m.q 285 → m.v 42 ≤ m.v 33 → False := by
  intro h alt
  rw [perm064 m, perm063 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1244 (m : Model) : m.q 285 < 1 → m.v 33 ≤ m.v 42 → False := by
  intro h alt
  rw [perm063 m, perm064 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1247 (m : Model) : 1 < m.q 285 → m.v 42 ≤ m.v 31 → False := by
  intro h alt
  rw [perm046 m, perm043 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
