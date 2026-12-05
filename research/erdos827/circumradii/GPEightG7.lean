import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c844 (m : Model) : m.q 229 = 1 → ¬ m.v 37 ≤ m.v 28 → False := by
  intro h alt
  rw [perm045 m, perm043 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c845 (m : Model) : 1 < m.q 229 → m.v 29 ≤ m.v 28 → False := by
  intro h alt
  rw [perm035 m, perm034 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c846 (m : Model) : m.q 229 < 1 → m.v 28 ≤ m.v 29 → False := by
  intro h alt
  rw [perm034 m, perm035 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c847 (m : Model) : m.q 229 = 1 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro h alt
  rw [perm034 m, perm035 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c848 (m : Model) : m.q 229 = 1 → ¬ m.v 29 ≤ m.v 28 → False := by
  intro h alt
  rw [perm035 m, perm034 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c849 (m : Model) : ¬ 1 < m.q 230 → ¬ m.q 230 < 1 → ¬ m.q 230 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c851 (m : Model) : 1 < m.q 230 → m.q 230 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c852 (m : Model) : m.q 230 < 1 → m.q 230 = 1 → False := by
  intro h g
  exact h.ne g

theorem c853 (m : Model) : ¬ m.q 230 < 1 → ¬ 1 < m.q 742 → False := by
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

theorem c854 (m : Model) : 1 < m.q 230 → ¬ 1 < m.q 742 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c855 (m : Model) : ¬ m.q 230 < 1 → ¬ 1 < m.q 238 → False := by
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

theorem c856 (m : Model) : 1 < m.q 230 → ¬ 1 < m.q 238 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c857 (m : Model) : ¬ m.q 230 < 1 → ¬ 1 < m.q 231 → False := by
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

theorem c858 (m : Model) : 1 < m.q 230 → ¬ 1 < m.q 231 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c859 (m : Model) : 1 < m.q 230 → m.v 230 ≤ m.v 38 → False := by
  intro h alt
  rw [perm463 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c860 (m : Model) : m.q 230 < 1 → m.v 38 ≤ m.v 230 → False := by
  intro h alt
  rw [perm460 m, perm463 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c863 (m : Model) : 1 < m.q 230 → m.v 230 ≤ m.v 30 → False := by
  intro h alt
  rw [perm364 m, perm360 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c864 (m : Model) : m.q 230 < 1 → m.v 30 ≤ m.v 230 → False := by
  intro h alt
  rw [perm360 m, perm364 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c867 (m : Model) : 1 < m.q 230 → m.v 230 ≤ m.v 28 → False := by
  intro h alt
  rw [perm346 m, perm340 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c868 (m : Model) : m.q 230 < 1 → m.v 28 ≤ m.v 230 → False := by
  intro h alt
  rw [perm340 m, perm346 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c869 (m : Model) : m.q 230 = 1 → ¬ m.v 28 ≤ m.v 230 → False := by
  intro h alt
  rw [perm340 m, perm346 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c871 (m : Model) : 1 < m.q 230 → m.v 38 ≤ m.v 30 → False := by
  intro h alt
  rw [perm064 m, perm063 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c872 (m : Model) : m.q 230 < 1 → m.v 30 ≤ m.v 38 → False := by
  intro h alt
  rw [perm063 m, perm064 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c874 (m : Model) : m.q 230 = 1 → ¬ m.v 38 ≤ m.v 30 → False := by
  intro h alt
  rw [perm064 m, perm063 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c875 (m : Model) : 1 < m.q 230 → m.v 38 ≤ m.v 28 → False := by
  intro h alt
  rw [perm046 m, perm043 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c876 (m : Model) : m.q 230 < 1 → m.v 28 ≤ m.v 38 → False := by
  intro h alt
  rw [perm043 m, perm046 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c877 (m : Model) : m.q 230 = 1 → ¬ m.v 28 ≤ m.v 38 → False := by
  intro h alt
  rw [perm043 m, perm046 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c879 (m : Model) : 1 < m.q 230 → m.v 30 ≤ m.v 28 → False := by
  intro h alt
  rw [perm036 m, perm034 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c880 (m : Model) : m.q 230 < 1 → m.v 28 ≤ m.v 30 → False := by
  intro h alt
  rw [perm034 m, perm036 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c883 (m : Model) : ¬ 1 < m.q 231 → ¬ m.q 231 < 1 → ¬ m.q 231 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c885 (m : Model) : 1 < m.q 231 → m.q 231 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c886 (m : Model) : m.q 231 < 1 → m.q 231 = 1 → False := by
  intro h g
  exact h.ne g

theorem c887 (m : Model) : ¬ m.q 231 < 1 → ¬ 1 < m.q 743 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c888 (m : Model) : 1 < m.q 231 → ¬ 1 < m.q 743 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c889 (m : Model) : ¬ m.q 231 < 1 → ¬ 1 < m.q 239 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c890 (m : Model) : 1 < m.q 231 → ¬ 1 < m.q 239 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c891 (m : Model) : 1 < m.q 231 → m.v 231 ≤ m.v 39 → False := by
  intro h alt
  rw [perm473 m, perm470 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c892 (m : Model) : m.q 231 < 1 → m.v 39 ≤ m.v 231 → False := by
  intro h alt
  rw [perm470 m, perm473 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c893 (m : Model) : m.q 231 = 1 → ¬ m.v 39 ≤ m.v 231 → False := by
  intro h alt
  rw [perm470 m, perm473 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c894 (m : Model) : m.q 231 = 1 → ¬ m.v 231 ≤ m.v 39 → False := by
  intro h alt
  rw [perm473 m, perm470 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c895 (m : Model) : 1 < m.q 231 → m.v 231 ≤ m.v 31 → False := by
  intro h alt
  rw [perm374 m, perm370 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c896 (m : Model) : m.q 231 < 1 → m.v 31 ≤ m.v 231 → False := by
  intro h alt
  rw [perm370 m, perm374 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c897 (m : Model) : m.q 231 = 1 → ¬ m.v 31 ≤ m.v 231 → False := by
  intro h alt
  rw [perm370 m, perm374 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c898 (m : Model) : m.q 231 = 1 → ¬ m.v 231 ≤ m.v 31 → False := by
  intro h alt
  rw [perm374 m, perm370 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c899 (m : Model) : 1 < m.q 231 → m.v 231 ≤ m.v 28 → False := by
  intro h alt
  rw [perm347 m, perm340 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c900 (m : Model) : m.q 231 < 1 → m.v 28 ≤ m.v 231 → False := by
  intro h alt
  rw [perm340 m, perm347 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c901 (m : Model) : m.q 231 = 1 → ¬ m.v 28 ≤ m.v 231 → False := by
  intro h alt
  rw [perm340 m, perm347 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c902 (m : Model) : m.q 231 = 1 → ¬ m.v 231 ≤ m.v 28 → False := by
  intro h alt
  rw [perm347 m, perm340 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c903 (m : Model) : 1 < m.q 231 → m.v 39 ≤ m.v 31 → False := by
  intro h alt
  rw [perm074 m, perm073 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c904 (m : Model) : m.q 231 < 1 → m.v 31 ≤ m.v 39 → False := by
  intro h alt
  rw [perm073 m, perm074 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c905 (m : Model) : m.q 231 = 1 → ¬ m.v 31 ≤ m.v 39 → False := by
  intro h alt
  rw [perm073 m, perm074 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c906 (m : Model) : m.q 231 = 1 → ¬ m.v 39 ≤ m.v 31 → False := by
  intro h alt
  rw [perm074 m, perm073 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c907 (m : Model) : 1 < m.q 231 → m.v 39 ≤ m.v 28 → False := by
  intro h alt
  rw [perm047 m, perm043 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c908 (m : Model) : m.q 231 < 1 → m.v 28 ≤ m.v 39 → False := by
  intro h alt
  rw [perm043 m, perm047 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c909 (m : Model) : m.q 231 = 1 → ¬ m.v 28 ≤ m.v 39 → False := by
  intro h alt
  rw [perm043 m, perm047 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c910 (m : Model) : m.q 231 = 1 → ¬ m.v 39 ≤ m.v 28 → False := by
  intro h alt
  rw [perm047 m, perm043 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c911 (m : Model) : 1 < m.q 231 → m.v 31 ≤ m.v 28 → False := by
  intro h alt
  rw [perm037 m, perm034 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c912 (m : Model) : m.q 231 < 1 → m.v 28 ≤ m.v 31 → False := by
  intro h alt
  rw [perm034 m, perm037 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c913 (m : Model) : m.q 231 = 1 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro h alt
  rw [perm034 m, perm037 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c914 (m : Model) : m.q 231 = 1 → ¬ m.v 31 ≤ m.v 28 → False := by
  intro h alt
  rw [perm037 m, perm034 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c915 (m : Model) : ¬ 1 < m.q 238 → ¬ m.q 238 < 1 → ¬ m.q 238 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c916 (m : Model) : 1 < m.q 238 → m.q 238 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c917 (m : Model) : 1 < m.q 238 → m.q 238 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c918 (m : Model) : m.q 238 < 1 → m.q 238 = 1 → False := by
  intro h g
  exact h.ne g

theorem c919 (m : Model) : ¬ m.q 238 < 1 → ¬ 1 < m.q 750 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c920 (m : Model) : 1 < m.q 238 → ¬ 1 < m.q 750 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c921 (m : Model) : ¬ m.q 238 < 1 → ¬ 1 < m.q 302 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c922 (m : Model) : 1 < m.q 238 → ¬ 1 < m.q 302 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c923 (m : Model) : ¬ m.q 238 < 1 → ¬ 1 < m.q 239 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c924 (m : Model) : 1 < m.q 238 → ¬ 1 < m.q 239 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))


end RectangularCircumradii.Signed.GPEight
