import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c925 (m : Model) : 1 < m.q 238 → m.v 238 ≤ m.v 46 → False := by
  intro h alt
  rw [perm563 m, perm560 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c926 (m : Model) : m.q 238 < 1 → m.v 46 ≤ m.v 238 → False := by
  intro h alt
  rw [perm560 m, perm563 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c928 (m : Model) : m.q 238 = 1 → ¬ m.v 238 ≤ m.v 46 → False := by
  intro h alt
  rw [perm563 m, perm560 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c929 (m : Model) : 1 < m.q 238 → m.v 238 ≤ m.v 30 → False := by
  intro h alt
  rw [perm365 m, perm360 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c930 (m : Model) : m.q 238 < 1 → m.v 30 ≤ m.v 238 → False := by
  intro h alt
  rw [perm360 m, perm365 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c932 (m : Model) : m.q 238 = 1 → ¬ m.v 238 ≤ m.v 30 → False := by
  intro h alt
  rw [perm365 m, perm360 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c933 (m : Model) : 1 < m.q 238 → m.v 238 ≤ m.v 29 → False := by
  intro h alt
  rw [perm356 m, perm350 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c934 (m : Model) : m.q 238 < 1 → m.v 29 ≤ m.v 238 → False := by
  intro h alt
  rw [perm350 m, perm356 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c935 (m : Model) : m.q 238 = 1 → ¬ m.v 29 ≤ m.v 238 → False := by
  intro h alt
  rw [perm350 m, perm356 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c936 (m : Model) : m.q 238 = 1 → ¬ m.v 238 ≤ m.v 29 → False := by
  intro h alt
  rw [perm356 m, perm350 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c937 (m : Model) : 1 < m.q 238 → m.v 46 ≤ m.v 30 → False := by
  intro h alt
  rw [perm065 m, perm063 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c938 (m : Model) : m.q 238 < 1 → m.v 30 ≤ m.v 46 → False := by
  intro h alt
  rw [perm063 m, perm065 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c939 (m : Model) : m.q 238 = 1 → ¬ m.v 30 ≤ m.v 46 → False := by
  intro h alt
  rw [perm063 m, perm065 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c940 (m : Model) : m.q 238 = 1 → ¬ m.v 46 ≤ m.v 30 → False := by
  intro h alt
  rw [perm065 m, perm063 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c941 (m : Model) : 1 < m.q 238 → m.v 46 ≤ m.v 29 → False := by
  intro h alt
  rw [perm056 m, perm053 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c942 (m : Model) : m.q 238 < 1 → m.v 29 ≤ m.v 46 → False := by
  intro h alt
  rw [perm053 m, perm056 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c943 (m : Model) : m.q 238 = 1 → ¬ m.v 29 ≤ m.v 46 → False := by
  intro h alt
  rw [perm053 m, perm056 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c944 (m : Model) : m.q 238 = 1 → ¬ m.v 46 ≤ m.v 29 → False := by
  intro h alt
  rw [perm056 m, perm053 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c945 (m : Model) : 1 < m.q 238 → m.v 30 ≤ m.v 29 → False := by
  intro h alt
  rw [perm036 m, perm035 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c946 (m : Model) : m.q 238 < 1 → m.v 29 ≤ m.v 30 → False := by
  intro h alt
  rw [perm035 m, perm036 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c949 (m : Model) : ¬ 1 < m.q 239 → ¬ m.q 239 < 1 → ¬ m.q 239 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c951 (m : Model) : 1 < m.q 239 → m.q 239 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c952 (m : Model) : m.q 239 < 1 → m.q 239 = 1 → False := by
  intro h g
  exact h.ne g

theorem c953 (m : Model) : ¬ m.q 239 < 1 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c954 (m : Model) : 1 < m.q 239 → ¬ 1 < m.q 751 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c955 (m : Model) : ¬ m.q 239 < 1 → ¬ 1 < m.q 303 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c956 (m : Model) : 1 < m.q 239 → ¬ 1 < m.q 303 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c957 (m : Model) : ¬ m.q 239 < 1 → ¬ 1 < m.q 247 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c958 (m : Model) : 1 < m.q 239 → ¬ 1 < m.q 247 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c959 (m : Model) : 1 < m.q 239 → m.v 239 ≤ m.v 47 → False := by
  intro h alt
  rw [perm573 m, perm570 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c960 (m : Model) : m.q 239 < 1 → m.v 47 ≤ m.v 239 → False := by
  intro h alt
  rw [perm570 m, perm573 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c961 (m : Model) : m.q 239 = 1 → ¬ m.v 47 ≤ m.v 239 → False := by
  intro h alt
  rw [perm570 m, perm573 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c962 (m : Model) : m.q 239 = 1 → ¬ m.v 239 ≤ m.v 47 → False := by
  intro h alt
  rw [perm573 m, perm570 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c963 (m : Model) : 1 < m.q 239 → m.v 239 ≤ m.v 31 → False := by
  intro h alt
  rw [perm375 m, perm370 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c964 (m : Model) : m.q 239 < 1 → m.v 31 ≤ m.v 239 → False := by
  intro h alt
  rw [perm370 m, perm375 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c965 (m : Model) : m.q 239 = 1 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro h alt
  rw [perm370 m, perm375 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c966 (m : Model) : m.q 239 = 1 → ¬ m.v 239 ≤ m.v 31 → False := by
  intro h alt
  rw [perm375 m, perm370 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c967 (m : Model) : 1 < m.q 239 → m.v 239 ≤ m.v 29 → False := by
  intro h alt
  rw [perm357 m, perm350 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c968 (m : Model) : m.q 239 < 1 → m.v 29 ≤ m.v 239 → False := by
  intro h alt
  rw [perm350 m, perm357 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c970 (m : Model) : m.q 239 = 1 → ¬ m.v 239 ≤ m.v 29 → False := by
  intro h alt
  rw [perm357 m, perm350 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c971 (m : Model) : 1 < m.q 239 → m.v 47 ≤ m.v 31 → False := by
  intro h alt
  rw [perm075 m, perm073 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c972 (m : Model) : m.q 239 < 1 → m.v 31 ≤ m.v 47 → False := by
  intro h alt
  rw [perm073 m, perm075 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c975 (m : Model) : 1 < m.q 239 → m.v 47 ≤ m.v 29 → False := by
  intro h alt
  rw [perm057 m, perm053 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c976 (m : Model) : m.q 239 < 1 → m.v 29 ≤ m.v 47 → False := by
  intro h alt
  rw [perm053 m, perm057 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c978 (m : Model) : m.q 239 = 1 → ¬ m.v 47 ≤ m.v 29 → False := by
  intro h alt
  rw [perm057 m, perm053 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c979 (m : Model) : 1 < m.q 239 → m.v 31 ≤ m.v 29 → False := by
  intro h alt
  rw [perm037 m, perm035 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c980 (m : Model) : m.q 239 < 1 → m.v 29 ≤ m.v 31 → False := by
  intro h alt
  rw [perm035 m, perm037 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c983 (m : Model) : ¬ 1 < m.q 247 → ¬ m.q 247 < 1 → ¬ m.q 247 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c985 (m : Model) : 1 < m.q 247 → m.q 247 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c991 (m : Model) : 1 < m.q 247 → m.v 247 ≤ m.v 55 → False := by
  intro h alt
  rw [perm673 m, perm670 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c995 (m : Model) : 1 < m.q 247 → m.v 247 ≤ m.v 31 → False := by
  intro h alt
  rw [perm376 m, perm370 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c998 (m : Model) : m.q 247 = 1 → ¬ m.v 247 ≤ m.v 31 → False := by
  intro h alt
  rw [perm376 m, perm370 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c999 (m : Model) : 1 < m.q 247 → m.v 247 ≤ m.v 30 → False := by
  intro h alt
  rw [perm367 m, perm360 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1002 (m : Model) : m.q 247 = 1 → ¬ m.v 247 ≤ m.v 30 → False := by
  intro h alt
  rw [perm367 m, perm360 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1003 (m : Model) : 1 < m.q 247 → m.v 55 ≤ m.v 31 → False := by
  intro h alt
  rw [perm076 m, perm073 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1006 (m : Model) : m.q 247 = 1 → ¬ m.v 55 ≤ m.v 31 → False := by
  intro h alt
  rw [perm076 m, perm073 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1008 (m : Model) : m.q 247 < 1 → m.v 30 ≤ m.v 55 → False := by
  intro h alt
  rw [perm063 m, perm067 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1010 (m : Model) : m.q 247 = 1 → ¬ m.v 55 ≤ m.v 30 → False := by
  intro h alt
  rw [perm067 m, perm063 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1011 (m : Model) : 1 < m.q 247 → m.v 31 ≤ m.v 30 → False := by
  intro h alt
  rw [perm037 m, perm036 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1015 (m : Model) : ¬ 1 < m.q 302 → ¬ m.q 302 < 1 → ¬ m.q 302 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1016 (m : Model) : 1 < m.q 302 → m.q 302 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c1017 (m : Model) : 1 < m.q 302 → m.q 302 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1019 (m : Model) : ¬ m.q 302 < 1 → ¬ 1 < m.q 814 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1021 (m : Model) : ¬ m.q 302 < 1 → ¬ 1 < m.q 303 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1022 (m : Model) : 1 < m.q 302 → ¬ 1 < m.q 303 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c1023 (m : Model) : 1 < m.q 302 → m.v 302 ≤ m.v 46 → False := by
  intro h alt
  rw [perm564 m, perm560 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1024 (m : Model) : m.q 302 < 1 → m.v 46 ≤ m.v 302 → False := by
  intro h alt
  rw [perm560 m, perm564 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1026 (m : Model) : m.q 302 = 1 → ¬ m.v 302 ≤ m.v 46 → False := by
  intro h alt
  rw [perm564 m, perm560 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1027 (m : Model) : 1 < m.q 302 → m.v 302 ≤ m.v 38 → False := by
  intro h alt
  rw [perm465 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1028 (m : Model) : m.q 302 < 1 → m.v 38 ≤ m.v 302 → False := by
  intro h alt
  rw [perm460 m, perm465 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.GPEight
