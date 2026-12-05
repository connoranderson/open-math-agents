import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1030 (m : Model) : m.q 302 = 1 → ¬ m.v 302 ≤ m.v 38 → False := by
  intro h alt
  rw [perm465 m, perm460 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1031 (m : Model) : 1 < m.q 302 → m.v 302 ≤ m.v 37 → False := by
  intro h alt
  rw [perm456 m, perm450 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1032 (m : Model) : m.q 302 < 1 → m.v 37 ≤ m.v 302 → False := by
  intro h alt
  rw [perm450 m, perm456 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1033 (m : Model) : m.q 302 = 1 → ¬ m.v 37 ≤ m.v 302 → False := by
  intro h alt
  rw [perm450 m, perm456 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1034 (m : Model) : m.q 302 = 1 → ¬ m.v 302 ≤ m.v 37 → False := by
  intro h alt
  rw [perm456 m, perm450 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1035 (m : Model) : 1 < m.q 302 → m.v 46 ≤ m.v 38 → False := by
  intro h alt
  rw [perm065 m, perm064 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1036 (m : Model) : m.q 302 < 1 → m.v 38 ≤ m.v 46 → False := by
  intro h alt
  rw [perm064 m, perm065 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1038 (m : Model) : m.q 302 = 1 → ¬ m.v 46 ≤ m.v 38 → False := by
  intro h alt
  rw [perm065 m, perm064 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1039 (m : Model) : 1 < m.q 302 → m.v 46 ≤ m.v 37 → False := by
  intro h alt
  rw [perm056 m, perm054 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1040 (m : Model) : m.q 302 < 1 → m.v 37 ≤ m.v 46 → False := by
  intro h alt
  rw [perm054 m, perm056 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1041 (m : Model) : m.q 302 = 1 → ¬ m.v 37 ≤ m.v 46 → False := by
  intro h alt
  rw [perm054 m, perm056 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1042 (m : Model) : m.q 302 = 1 → ¬ m.v 46 ≤ m.v 37 → False := by
  intro h alt
  rw [perm056 m, perm054 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1043 (m : Model) : 1 < m.q 302 → m.v 38 ≤ m.v 37 → False := by
  intro h alt
  rw [perm046 m, perm045 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1044 (m : Model) : m.q 302 < 1 → m.v 37 ≤ m.v 38 → False := by
  intro h alt
  rw [perm045 m, perm046 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1045 (m : Model) : m.q 302 = 1 → ¬ m.v 37 ≤ m.v 38 → False := by
  intro h alt
  rw [perm045 m, perm046 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1047 (m : Model) : ¬ 1 < m.q 303 → ¬ m.q 303 < 1 → ¬ m.q 303 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1049 (m : Model) : 1 < m.q 303 → m.q 303 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1051 (m : Model) : ¬ m.q 303 < 1 → ¬ 1 < m.q 815 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1053 (m : Model) : ¬ m.q 303 < 1 → ¬ 1 < m.q 311 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1055 (m : Model) : 1 < m.q 303 → m.v 303 ≤ m.v 47 → False := by
  intro h alt
  rw [perm574 m, perm570 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1056 (m : Model) : m.q 303 < 1 → m.v 47 ≤ m.v 303 → False := by
  intro h alt
  rw [perm570 m, perm574 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1057 (m : Model) : m.q 303 = 1 → ¬ m.v 47 ≤ m.v 303 → False := by
  intro h alt
  rw [perm570 m, perm574 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1059 (m : Model) : 1 < m.q 303 → m.v 303 ≤ m.v 39 → False := by
  intro h alt
  rw [perm475 m, perm470 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1060 (m : Model) : m.q 303 < 1 → m.v 39 ≤ m.v 303 → False := by
  intro h alt
  rw [perm470 m, perm475 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1062 (m : Model) : m.q 303 = 1 → ¬ m.v 303 ≤ m.v 39 → False := by
  intro h alt
  rw [perm475 m, perm470 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1063 (m : Model) : 1 < m.q 303 → m.v 303 ≤ m.v 37 → False := by
  intro h alt
  rw [perm457 m, perm450 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1064 (m : Model) : m.q 303 < 1 → m.v 37 ≤ m.v 303 → False := by
  intro h alt
  rw [perm450 m, perm457 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1066 (m : Model) : m.q 303 = 1 → ¬ m.v 303 ≤ m.v 37 → False := by
  intro h alt
  rw [perm457 m, perm450 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1067 (m : Model) : 1 < m.q 303 → m.v 47 ≤ m.v 39 → False := by
  intro h alt
  rw [perm075 m, perm074 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1068 (m : Model) : m.q 303 < 1 → m.v 39 ≤ m.v 47 → False := by
  intro h alt
  rw [perm074 m, perm075 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1069 (m : Model) : m.q 303 = 1 → ¬ m.v 39 ≤ m.v 47 → False := by
  intro h alt
  rw [perm074 m, perm075 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1071 (m : Model) : 1 < m.q 303 → m.v 47 ≤ m.v 37 → False := by
  intro h alt
  rw [perm057 m, perm054 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1072 (m : Model) : m.q 303 < 1 → m.v 37 ≤ m.v 47 → False := by
  intro h alt
  rw [perm054 m, perm057 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1075 (m : Model) : 1 < m.q 303 → m.v 39 ≤ m.v 37 → False := by
  intro h alt
  rw [perm047 m, perm045 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1076 (m : Model) : m.q 303 < 1 → m.v 37 ≤ m.v 39 → False := by
  intro h alt
  rw [perm045 m, perm047 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1077 (m : Model) : m.q 303 = 1 → ¬ m.v 37 ≤ m.v 39 → False := by
  intro h alt
  rw [perm045 m, perm047 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1078 (m : Model) : m.q 303 = 1 → ¬ m.v 39 ≤ m.v 37 → False := by
  intro h alt
  rw [perm047 m, perm045 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1081 (m : Model) : 1 < m.q 311 → m.q 311 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1086 (m : Model) : 1 < m.q 311 → ¬ 1 < m.q 375 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c1087 (m : Model) : 1 < m.q 311 → m.v 311 ≤ m.v 55 → False := by
  intro h alt
  rw [perm674 m, perm670 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1091 (m : Model) : 1 < m.q 311 → m.v 311 ≤ m.v 39 → False := by
  intro h alt
  rw [perm476 m, perm470 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1095 (m : Model) : 1 < m.q 311 → m.v 311 ≤ m.v 38 → False := by
  intro h alt
  rw [perm467 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1099 (m : Model) : 1 < m.q 311 → m.v 55 ≤ m.v 39 → False := by
  intro h alt
  rw [perm076 m, perm074 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1103 (m : Model) : 1 < m.q 311 → m.v 55 ≤ m.v 38 → False := by
  intro h alt
  rw [perm067 m, perm064 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1107 (m : Model) : 1 < m.q 311 → m.v 39 ≤ m.v 38 → False := by
  intro h alt
  rw [perm047 m, perm046 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1115 (m : Model) : ¬ m.q 375 < 1 → ¬ 1 < m.q 887 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 5 * m.x 6 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1122 (m : Model) : m.q 375 < 1 → m.v 47 ≤ m.v 375 → False := by
  intro h alt
  rw [perm570 m, perm576 m] at alt
  change m.x 0 * m.x 5 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1124 (m : Model) : m.q 375 = 1 → ¬ m.v 375 ≤ m.v 47 → False := by
  intro h alt
  rw [perm576 m, perm570 m] at alt
  change m.x 0 * m.x 5 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1125 (m : Model) : 1 < m.q 375 → m.v 375 ≤ m.v 46 → False := by
  intro h alt
  rw [perm567 m, perm560 m] at alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1129 (m : Model) : 1 < m.q 375 → m.v 55 ≤ m.v 47 → False := by
  intro h alt
  rw [perm076 m, perm075 m] at alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1133 (m : Model) : 1 < m.q 375 → m.v 55 ≤ m.v 46 → False := by
  intro h alt
  rw [perm067 m, perm065 m] at alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1137 (m : Model) : 1 < m.q 375 → m.v 47 ≤ m.v 46 → False := by
  intro h alt
  rw [perm057 m, perm056 m] at alt
  change 1 < m.x 0 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1141 (m : Model) : ¬ 1 < m.q 668 → ¬ m.q 668 < 1 → ¬ m.q 668 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1144 (m : Model) : m.q 668 < 1 → m.q 668 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1145 (m : Model) : ¬ m.q 668 < 1 → ¬ 1 < m.q 669 → False := by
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

theorem c1148 (m : Model) : m.q 668 < 1 → m.v 92 ≤ m.v 156 → False := by
  intro h alt
  rw [perm341 m, perm342 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1149 (m : Model) : m.q 668 = 1 → ¬ m.v 92 ≤ m.v 156 → False := by
  intro h alt
  rw [perm341 m, perm342 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1150 (m : Model) : m.q 668 = 1 → ¬ m.v 156 ≤ m.v 92 → False := by
  intro h alt
  rw [perm342 m, perm341 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c1152 (m : Model) : m.q 668 < 1 → m.v 84 ≤ m.v 156 → False := by
  intro h alt
  rw [perm241 m, perm243 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1153 (m : Model) : m.q 668 = 1 → ¬ m.v 84 ≤ m.v 156 → False := by
  intro h alt
  rw [perm241 m, perm243 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1156 (m : Model) : m.q 668 < 1 → m.v 83 ≤ m.v 156 → False := by
  intro h alt
  rw [perm231 m, perm234 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1160 (m : Model) : m.q 668 < 1 → m.v 84 ≤ m.v 92 → False := by
  intro h alt
  rw [perm142 m, perm143 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1164 (m : Model) : m.q 668 < 1 → m.v 83 ≤ m.v 92 → False := by
  intro h alt
  rw [perm132 m, perm134 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1168 (m : Model) : m.q 668 < 1 → m.v 83 ≤ m.v 84 → False := by
  intro h alt
  rw [perm123 m, perm124 m] at alt
  change m.x 1 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1171 (m : Model) : ¬ 1 < m.q 669 → ¬ m.q 669 < 1 → ¬ m.q 669 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1174 (m : Model) : m.q 669 < 1 → m.q 669 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1175 (m : Model) : ¬ m.q 669 < 1 → ¬ 1 < m.q 677 → False := by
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

theorem c1176 (m : Model) : 1 < m.q 669 → ¬ 1 < m.q 677 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c1177 (m : Model) : ¬ m.q 669 < 1 → ¬ 1 < m.q 670 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1178 (m : Model) : 1 < m.q 669 → ¬ 1 < m.q 670 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 6))


end RectangularCircumradii.Signed.GPEight
