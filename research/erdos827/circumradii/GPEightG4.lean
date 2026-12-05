import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c581 (m : Model) : ¬ 1 < m.q 159 → ¬ m.q 159 < 1 → ¬ m.q 159 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c583 (m : Model) : 1 < m.q 159 → m.q 159 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c584 (m : Model) : m.q 159 < 1 → m.q 159 = 1 → False := by
  intro h g
  exact h.ne g

theorem c585 (m : Model) : ¬ m.q 159 < 1 → ¬ 1 < m.q 671 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c586 (m : Model) : 1 < m.q 159 → ¬ 1 < m.q 671 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (7 : Fin 8) ≤ 7))

theorem c587 (m : Model) : ¬ m.q 159 < 1 → ¬ 1 < m.q 167 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c588 (m : Model) : 1 < m.q 159 → ¬ 1 < m.q 167 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c589 (m : Model) : 1 < m.q 159 → m.v 159 ≤ m.v 31 → False := by
  intro h alt
  rw [perm372 m, perm370 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c590 (m : Model) : m.q 159 < 1 → m.v 31 ≤ m.v 159 → False := by
  intro h alt
  rw [perm370 m, perm372 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c591 (m : Model) : m.q 159 = 1 → ¬ m.v 31 ≤ m.v 159 → False := by
  intro h alt
  rw [perm370 m, perm372 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c592 (m : Model) : m.q 159 = 1 → ¬ m.v 159 ≤ m.v 31 → False := by
  intro h alt
  rw [perm372 m, perm370 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c593 (m : Model) : 1 < m.q 159 → m.v 159 ≤ m.v 23 → False := by
  intro h alt
  rw [perm273 m, perm270 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c594 (m : Model) : m.q 159 < 1 → m.v 23 ≤ m.v 159 → False := by
  intro h alt
  rw [perm270 m, perm273 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c595 (m : Model) : m.q 159 = 1 → ¬ m.v 23 ≤ m.v 159 → False := by
  intro h alt
  rw [perm270 m, perm273 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c596 (m : Model) : m.q 159 = 1 → ¬ m.v 159 ≤ m.v 23 → False := by
  intro h alt
  rw [perm273 m, perm270 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c597 (m : Model) : 1 < m.q 159 → m.v 159 ≤ m.v 19 → False := by
  intro h alt
  rw [perm237 m, perm230 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c598 (m : Model) : m.q 159 < 1 → m.v 19 ≤ m.v 159 → False := by
  intro h alt
  rw [perm230 m, perm237 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c599 (m : Model) : m.q 159 = 1 → ¬ m.v 19 ≤ m.v 159 → False := by
  intro h alt
  rw [perm230 m, perm237 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c600 (m : Model) : m.q 159 = 1 → ¬ m.v 159 ≤ m.v 19 → False := by
  intro h alt
  rw [perm237 m, perm230 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c601 (m : Model) : 1 < m.q 159 → m.v 31 ≤ m.v 23 → False := by
  intro h alt
  rw [perm073 m, perm072 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c602 (m : Model) : m.q 159 < 1 → m.v 23 ≤ m.v 31 → False := by
  intro h alt
  rw [perm072 m, perm073 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c603 (m : Model) : m.q 159 = 1 → ¬ m.v 23 ≤ m.v 31 → False := by
  intro h alt
  rw [perm072 m, perm073 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c604 (m : Model) : m.q 159 = 1 → ¬ m.v 31 ≤ m.v 23 → False := by
  intro h alt
  rw [perm073 m, perm072 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c605 (m : Model) : 1 < m.q 159 → m.v 31 ≤ m.v 19 → False := by
  intro h alt
  rw [perm037 m, perm032 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c606 (m : Model) : m.q 159 < 1 → m.v 19 ≤ m.v 31 → False := by
  intro h alt
  rw [perm032 m, perm037 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c607 (m : Model) : m.q 159 = 1 → ¬ m.v 19 ≤ m.v 31 → False := by
  intro h alt
  rw [perm032 m, perm037 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c608 (m : Model) : m.q 159 = 1 → ¬ m.v 31 ≤ m.v 19 → False := by
  intro h alt
  rw [perm037 m, perm032 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c609 (m : Model) : 1 < m.q 159 → m.v 23 ≤ m.v 19 → False := by
  intro h alt
  rw [perm027 m, perm023 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c610 (m : Model) : m.q 159 < 1 → m.v 19 ≤ m.v 23 → False := by
  intro h alt
  rw [perm023 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c611 (m : Model) : m.q 159 = 1 → ¬ m.v 19 ≤ m.v 23 → False := by
  intro h alt
  rw [perm023 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c613 (m : Model) : ¬ 1 < m.q 165 → ¬ m.q 165 < 1 → ¬ m.q 165 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c615 (m : Model) : 1 < m.q 165 → m.q 165 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c616 (m : Model) : m.q 165 < 1 → m.q 165 = 1 → False := by
  intro h g
  exact h.ne g

theorem c618 (m : Model) : 1 < m.q 165 → ¬ 1 < m.q 677 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c619 (m : Model) : ¬ m.q 165 < 1 → ¬ 1 < m.q 229 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c620 (m : Model) : 1 < m.q 165 → ¬ 1 < m.q 229 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c621 (m : Model) : ¬ m.q 165 < 1 → ¬ 1 < m.q 166 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c622 (m : Model) : 1 < m.q 165 → ¬ 1 < m.q 166 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6))

theorem c623 (m : Model) : 1 < m.q 165 → m.v 165 ≤ m.v 37 → False := by
  intro h alt
  rw [perm452 m, perm450 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c624 (m : Model) : m.q 165 < 1 → m.v 37 ≤ m.v 165 → False := by
  intro h alt
  rw [perm450 m, perm452 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c627 (m : Model) : 1 < m.q 165 → m.v 165 ≤ m.v 21 → False := by
  intro h alt
  rw [perm254 m, perm250 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c628 (m : Model) : m.q 165 < 1 → m.v 21 ≤ m.v 165 → False := by
  intro h alt
  rw [perm250 m, perm254 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c629 (m : Model) : m.q 165 = 1 → ¬ m.v 21 ≤ m.v 165 → False := by
  intro h alt
  rw [perm250 m, perm254 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c631 (m : Model) : 1 < m.q 165 → m.v 165 ≤ m.v 20 → False := by
  intro h alt
  rw [perm245 m, perm240 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c632 (m : Model) : m.q 165 < 1 → m.v 20 ≤ m.v 165 → False := by
  intro h alt
  rw [perm240 m, perm245 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c633 (m : Model) : m.q 165 = 1 → ¬ m.v 20 ≤ m.v 165 → False := by
  intro h alt
  rw [perm240 m, perm245 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c635 (m : Model) : 1 < m.q 165 → m.v 37 ≤ m.v 21 → False := by
  intro h alt
  rw [perm054 m, perm052 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c636 (m : Model) : m.q 165 < 1 → m.v 21 ≤ m.v 37 → False := by
  intro h alt
  rw [perm052 m, perm054 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c638 (m : Model) : m.q 165 = 1 → ¬ m.v 37 ≤ m.v 21 → False := by
  intro h alt
  rw [perm054 m, perm052 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c639 (m : Model) : 1 < m.q 165 → m.v 37 ≤ m.v 20 → False := by
  intro h alt
  rw [perm045 m, perm042 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c640 (m : Model) : m.q 165 < 1 → m.v 20 ≤ m.v 37 → False := by
  intro h alt
  rw [perm042 m, perm045 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c643 (m : Model) : 1 < m.q 165 → m.v 21 ≤ m.v 20 → False := by
  intro h alt
  rw [perm025 m, perm024 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c644 (m : Model) : m.q 165 < 1 → m.v 20 ≤ m.v 21 → False := by
  intro h alt
  rw [perm024 m, perm025 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c647 (m : Model) : ¬ 1 < m.q 166 → ¬ m.q 166 < 1 → ¬ m.q 166 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c648 (m : Model) : 1 < m.q 166 → m.q 166 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c649 (m : Model) : 1 < m.q 166 → m.q 166 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c650 (m : Model) : m.q 166 < 1 → m.q 166 = 1 → False := by
  intro h g
  exact h.ne g

theorem c651 (m : Model) : ¬ m.q 166 < 1 → ¬ 1 < m.q 678 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c653 (m : Model) : ¬ m.q 166 < 1 → ¬ 1 < m.q 230 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c654 (m : Model) : 1 < m.q 166 → ¬ 1 < m.q 230 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 6))

theorem c655 (m : Model) : ¬ m.q 166 < 1 → ¬ 1 < m.q 174 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c656 (m : Model) : 1 < m.q 166 → ¬ 1 < m.q 174 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c657 (m : Model) : ¬ m.q 166 < 1 → ¬ 1 < m.q 167 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c658 (m : Model) : 1 < m.q 166 → ¬ 1 < m.q 167 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (6 : Fin 8) ≤ 7))

theorem c659 (m : Model) : 1 < m.q 166 → m.v 166 ≤ m.v 38 → False := by
  intro h alt
  rw [perm462 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c660 (m : Model) : m.q 166 < 1 → m.v 38 ≤ m.v 166 → False := by
  intro h alt
  rw [perm460 m, perm462 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c663 (m : Model) : 1 < m.q 166 → m.v 166 ≤ m.v 22 → False := by
  intro h alt
  rw [perm264 m, perm260 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c664 (m : Model) : m.q 166 < 1 → m.v 22 ≤ m.v 166 → False := by
  intro h alt
  rw [perm260 m, perm264 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c665 (m : Model) : m.q 166 = 1 → ¬ m.v 22 ≤ m.v 166 → False := by
  intro h alt
  rw [perm260 m, perm264 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c667 (m : Model) : 1 < m.q 166 → m.v 166 ≤ m.v 20 → False := by
  intro h alt
  rw [perm246 m, perm240 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.GPEight
