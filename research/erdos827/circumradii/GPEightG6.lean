import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c757 (m : Model) : ¬ m.q 175 < 1 → ¬ 1 < m.q 239 → False := by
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

theorem c758 (m : Model) : 1 < m.q 175 → ¬ 1 < m.q 239 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c759 (m : Model) : ¬ m.q 175 < 1 → ¬ 1 < m.q 183 → False := by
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

theorem c760 (m : Model) : 1 < m.q 175 → ¬ 1 < m.q 183 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c761 (m : Model) : 1 < m.q 175 → m.v 175 ≤ m.v 47 → False := by
  intro h alt
  rw [perm572 m, perm570 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c762 (m : Model) : m.q 175 < 1 → m.v 47 ≤ m.v 175 → False := by
  intro h alt
  rw [perm570 m, perm572 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c763 (m : Model) : m.q 175 = 1 → ¬ m.v 47 ≤ m.v 175 → False := by
  intro h alt
  rw [perm570 m, perm572 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c764 (m : Model) : m.q 175 = 1 → ¬ m.v 175 ≤ m.v 47 → False := by
  intro h alt
  rw [perm572 m, perm570 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c765 (m : Model) : 1 < m.q 175 → m.v 175 ≤ m.v 23 → False := by
  intro h alt
  rw [perm275 m, perm270 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c766 (m : Model) : m.q 175 < 1 → m.v 23 ≤ m.v 175 → False := by
  intro h alt
  rw [perm270 m, perm275 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c768 (m : Model) : m.q 175 = 1 → ¬ m.v 175 ≤ m.v 23 → False := by
  intro h alt
  rw [perm275 m, perm270 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c769 (m : Model) : 1 < m.q 175 → m.v 175 ≤ m.v 21 → False := by
  intro h alt
  rw [perm257 m, perm250 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c770 (m : Model) : m.q 175 < 1 → m.v 21 ≤ m.v 175 → False := by
  intro h alt
  rw [perm250 m, perm257 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c772 (m : Model) : m.q 175 = 1 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro h alt
  rw [perm257 m, perm250 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c773 (m : Model) : 1 < m.q 175 → m.v 47 ≤ m.v 23 → False := by
  intro h alt
  rw [perm075 m, perm072 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c774 (m : Model) : m.q 175 < 1 → m.v 23 ≤ m.v 47 → False := by
  intro h alt
  rw [perm072 m, perm075 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c775 (m : Model) : m.q 175 = 1 → ¬ m.v 23 ≤ m.v 47 → False := by
  intro h alt
  rw [perm072 m, perm075 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c776 (m : Model) : m.q 175 = 1 → ¬ m.v 47 ≤ m.v 23 → False := by
  intro h alt
  rw [perm075 m, perm072 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c777 (m : Model) : 1 < m.q 175 → m.v 47 ≤ m.v 21 → False := by
  intro h alt
  rw [perm057 m, perm052 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c778 (m : Model) : m.q 175 < 1 → m.v 21 ≤ m.v 47 → False := by
  intro h alt
  rw [perm052 m, perm057 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c781 (m : Model) : 1 < m.q 175 → m.v 23 ≤ m.v 21 → False := by
  intro h alt
  rw [perm027 m, perm025 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c782 (m : Model) : m.q 175 < 1 → m.v 21 ≤ m.v 23 → False := by
  intro h alt
  rw [perm025 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c783 (m : Model) : m.q 175 = 1 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro h alt
  rw [perm025 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c785 (m : Model) : ¬ 1 < m.q 183 → ¬ m.q 183 < 1 → ¬ m.q 183 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c787 (m : Model) : 1 < m.q 183 → m.q 183 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c788 (m : Model) : m.q 183 < 1 → m.q 183 = 1 → False := by
  intro h g
  exact h.ne g

theorem c789 (m : Model) : ¬ m.q 183 < 1 → ¬ 1 < m.q 695 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c790 (m : Model) : 1 < m.q 183 → ¬ 1 < m.q 695 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c791 (m : Model) : ¬ m.q 183 < 1 → ¬ 1 < m.q 247 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c792 (m : Model) : 1 < m.q 183 → ¬ 1 < m.q 247 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c793 (m : Model) : 1 < m.q 183 → m.v 183 ≤ m.v 55 → False := by
  intro h alt
  rw [perm672 m, perm670 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c794 (m : Model) : m.q 183 < 1 → m.v 55 ≤ m.v 183 → False := by
  intro h alt
  rw [perm670 m, perm672 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c797 (m : Model) : 1 < m.q 183 → m.v 183 ≤ m.v 23 → False := by
  intro h alt
  rw [perm276 m, perm270 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c798 (m : Model) : m.q 183 < 1 → m.v 23 ≤ m.v 183 → False := by
  intro h alt
  rw [perm270 m, perm276 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c801 (m : Model) : 1 < m.q 183 → m.v 183 ≤ m.v 22 → False := by
  intro h alt
  rw [perm267 m, perm260 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c802 (m : Model) : m.q 183 < 1 → m.v 22 ≤ m.v 183 → False := by
  intro h alt
  rw [perm260 m, perm267 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c804 (m : Model) : m.q 183 = 1 → ¬ m.v 183 ≤ m.v 22 → False := by
  intro h alt
  rw [perm267 m, perm260 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c805 (m : Model) : 1 < m.q 183 → m.v 55 ≤ m.v 23 → False := by
  intro h alt
  rw [perm076 m, perm072 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c806 (m : Model) : m.q 183 < 1 → m.v 23 ≤ m.v 55 → False := by
  intro h alt
  rw [perm072 m, perm076 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c809 (m : Model) : 1 < m.q 183 → m.v 55 ≤ m.v 22 → False := by
  intro h alt
  rw [perm067 m, perm062 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c810 (m : Model) : m.q 183 < 1 → m.v 22 ≤ m.v 55 → False := by
  intro h alt
  rw [perm062 m, perm067 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c812 (m : Model) : m.q 183 = 1 → ¬ m.v 55 ≤ m.v 22 → False := by
  intro h alt
  rw [perm067 m, perm062 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c813 (m : Model) : 1 < m.q 183 → m.v 23 ≤ m.v 22 → False := by
  intro h alt
  rw [perm027 m, perm026 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c814 (m : Model) : m.q 183 < 1 → m.v 22 ≤ m.v 23 → False := by
  intro h alt
  rw [perm026 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c816 (m : Model) : m.q 183 = 1 → ¬ m.v 23 ≤ m.v 22 → False := by
  intro h alt
  rw [perm027 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c817 (m : Model) : ¬ 1 < m.q 229 → ¬ m.q 229 < 1 → ¬ m.q 229 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c818 (m : Model) : 1 < m.q 229 → m.q 229 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c819 (m : Model) : 1 < m.q 229 → m.q 229 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c820 (m : Model) : m.q 229 < 1 → m.q 229 = 1 → False := by
  intro h g
  exact h.ne g

theorem c821 (m : Model) : ¬ m.q 229 < 1 → ¬ 1 < m.q 741 → False := by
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

theorem c822 (m : Model) : 1 < m.q 229 → ¬ 1 < m.q 741 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c823 (m : Model) : ¬ m.q 229 < 1 → ¬ 1 < m.q 230 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c824 (m : Model) : 1 < m.q 229 → ¬ 1 < m.q 230 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c825 (m : Model) : 1 < m.q 229 → m.v 229 ≤ m.v 37 → False := by
  intro h alt
  rw [perm453 m, perm450 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c826 (m : Model) : m.q 229 < 1 → m.v 37 ≤ m.v 229 → False := by
  intro h alt
  rw [perm450 m, perm453 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c827 (m : Model) : m.q 229 = 1 → ¬ m.v 37 ≤ m.v 229 → False := by
  intro h alt
  rw [perm450 m, perm453 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c828 (m : Model) : m.q 229 = 1 → ¬ m.v 229 ≤ m.v 37 → False := by
  intro h alt
  rw [perm453 m, perm450 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c829 (m : Model) : 1 < m.q 229 → m.v 229 ≤ m.v 29 → False := by
  intro h alt
  rw [perm354 m, perm350 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c830 (m : Model) : m.q 229 < 1 → m.v 29 ≤ m.v 229 → False := by
  intro h alt
  rw [perm350 m, perm354 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c831 (m : Model) : m.q 229 = 1 → ¬ m.v 29 ≤ m.v 229 → False := by
  intro h alt
  rw [perm350 m, perm354 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c832 (m : Model) : m.q 229 = 1 → ¬ m.v 229 ≤ m.v 29 → False := by
  intro h alt
  rw [perm354 m, perm350 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c833 (m : Model) : 1 < m.q 229 → m.v 229 ≤ m.v 28 → False := by
  intro h alt
  rw [perm345 m, perm340 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c835 (m : Model) : m.q 229 = 1 → ¬ m.v 28 ≤ m.v 229 → False := by
  intro h alt
  rw [perm340 m, perm345 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c836 (m : Model) : m.q 229 = 1 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro h alt
  rw [perm345 m, perm340 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c837 (m : Model) : 1 < m.q 229 → m.v 37 ≤ m.v 29 → False := by
  intro h alt
  rw [perm054 m, perm053 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c838 (m : Model) : m.q 229 < 1 → m.v 29 ≤ m.v 37 → False := by
  intro h alt
  rw [perm053 m, perm054 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c839 (m : Model) : m.q 229 = 1 → ¬ m.v 29 ≤ m.v 37 → False := by
  intro h alt
  rw [perm053 m, perm054 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c841 (m : Model) : 1 < m.q 229 → m.v 37 ≤ m.v 28 → False := by
  intro h alt
  rw [perm045 m, perm043 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c842 (m : Model) : m.q 229 < 1 → m.v 28 ≤ m.v 37 → False := by
  intro h alt
  rw [perm043 m, perm045 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c843 (m : Model) : m.q 229 = 1 → ¬ m.v 28 ≤ m.v 37 → False := by
  intro h alt
  rw [perm043 m, perm045 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge


end RectangularCircumradii.Signed.GPEight
