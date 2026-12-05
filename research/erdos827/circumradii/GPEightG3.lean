import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c456 (m : Model) : 1 < m.q 119 → ¬ 1 < m.q 183 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c457 (m : Model) : 1 < m.q 119 → m.v 119 ≤ m.v 55 → False := by
  intro h alt
  rw [perm671 m, perm670 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c458 (m : Model) : m.q 119 < 1 → m.v 55 ≤ m.v 119 → False := by
  intro h alt
  rw [perm670 m, perm671 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c459 (m : Model) : m.q 119 = 1 → ¬ m.v 55 ≤ m.v 119 → False := by
  intro h alt
  rw [perm670 m, perm671 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c461 (m : Model) : 1 < m.q 119 → m.v 119 ≤ m.v 15 → False := by
  intro h alt
  rw [perm176 m, perm170 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c462 (m : Model) : m.q 119 < 1 → m.v 15 ≤ m.v 119 → False := by
  intro h alt
  rw [perm170 m, perm176 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c465 (m : Model) : 1 < m.q 119 → m.v 119 ≤ m.v 14 → False := by
  intro h alt
  rw [perm167 m, perm160 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c466 (m : Model) : m.q 119 < 1 → m.v 14 ≤ m.v 119 → False := by
  intro h alt
  rw [perm160 m, perm167 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c467 (m : Model) : m.q 119 = 1 → ¬ m.v 14 ≤ m.v 119 → False := by
  intro h alt
  rw [perm160 m, perm167 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c468 (m : Model) : m.q 119 = 1 → ¬ m.v 119 ≤ m.v 14 → False := by
  intro h alt
  rw [perm167 m, perm160 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c470 (m : Model) : m.q 119 < 1 → m.v 15 ≤ m.v 55 → False := by
  intro h alt
  rw [perm071 m, perm076 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c471 (m : Model) : m.q 119 = 1 → ¬ m.v 15 ≤ m.v 55 → False := by
  intro h alt
  rw [perm071 m, perm076 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c473 (m : Model) : 1 < m.q 119 → m.v 55 ≤ m.v 14 → False := by
  intro h alt
  rw [perm067 m, perm061 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c474 (m : Model) : m.q 119 < 1 → m.v 14 ≤ m.v 55 → False := by
  intro h alt
  rw [perm061 m, perm067 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c475 (m : Model) : m.q 119 = 1 → ¬ m.v 14 ≤ m.v 55 → False := by
  intro h alt
  rw [perm061 m, perm067 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c476 (m : Model) : m.q 119 = 1 → ¬ m.v 55 ≤ m.v 14 → False := by
  intro h alt
  rw [perm067 m, perm061 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c477 (m : Model) : 1 < m.q 119 → m.v 15 ≤ m.v 14 → False := by
  intro h alt
  rw [perm017 m, perm016 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c478 (m : Model) : m.q 119 < 1 → m.v 14 ≤ m.v 15 → False := by
  intro h alt
  rw [perm016 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c484 (m : Model) : m.q 156 < 1 → m.q 156 = 1 → False := by
  intro h g
  exact h.ne g

theorem c485 (m : Model) : ¬ m.q 156 < 1 → ¬ 1 < m.q 668 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 4 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c490 (m : Model) : m.q 156 < 1 → m.v 28 ≤ m.v 156 → False := by
  intro h alt
  rw [perm340 m, perm342 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c494 (m : Model) : m.q 156 < 1 → m.v 20 ≤ m.v 156 → False := by
  intro h alt
  rw [perm240 m, perm243 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c498 (m : Model) : m.q 156 < 1 → m.v 19 ≤ m.v 156 → False := by
  intro h alt
  rw [perm230 m, perm234 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c502 (m : Model) : m.q 156 < 1 → m.v 20 ≤ m.v 28 → False := by
  intro h alt
  rw [perm042 m, perm043 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c506 (m : Model) : m.q 156 < 1 → m.v 19 ≤ m.v 28 → False := by
  intro h alt
  rw [perm032 m, perm034 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c510 (m : Model) : m.q 156 < 1 → m.v 19 ≤ m.v 20 → False := by
  intro h alt
  rw [perm023 m, perm024 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c513 (m : Model) : ¬ 1 < m.q 157 → ¬ m.q 157 < 1 → ¬ m.q 157 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c514 (m : Model) : 1 < m.q 157 → m.q 157 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c516 (m : Model) : m.q 157 < 1 → m.q 157 = 1 → False := by
  intro h g
  exact h.ne g

theorem c519 (m : Model) : ¬ m.q 157 < 1 → ¬ 1 < m.q 165 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c521 (m : Model) : ¬ m.q 157 < 1 → ¬ 1 < m.q 158 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c523 (m : Model) : 1 < m.q 157 → m.v 157 ≤ m.v 29 → False := by
  intro h alt
  rw [perm352 m, perm350 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c524 (m : Model) : m.q 157 < 1 → m.v 29 ≤ m.v 157 → False := by
  intro h alt
  rw [perm350 m, perm352 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c525 (m : Model) : m.q 157 = 1 → ¬ m.v 29 ≤ m.v 157 → False := by
  intro h alt
  rw [perm350 m, perm352 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c526 (m : Model) : m.q 157 = 1 → ¬ m.v 157 ≤ m.v 29 → False := by
  intro h alt
  rw [perm352 m, perm350 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c527 (m : Model) : 1 < m.q 157 → m.v 157 ≤ m.v 21 → False := by
  intro h alt
  rw [perm253 m, perm250 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c528 (m : Model) : m.q 157 < 1 → m.v 21 ≤ m.v 157 → False := by
  intro h alt
  rw [perm250 m, perm253 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c529 (m : Model) : m.q 157 = 1 → ¬ m.v 21 ≤ m.v 157 → False := by
  intro h alt
  rw [perm250 m, perm253 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c531 (m : Model) : 1 < m.q 157 → m.v 157 ≤ m.v 19 → False := by
  intro h alt
  rw [perm235 m, perm230 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c532 (m : Model) : m.q 157 < 1 → m.v 19 ≤ m.v 157 → False := by
  intro h alt
  rw [perm230 m, perm235 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c533 (m : Model) : m.q 157 = 1 → ¬ m.v 19 ≤ m.v 157 → False := by
  intro h alt
  rw [perm230 m, perm235 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c535 (m : Model) : 1 < m.q 157 → m.v 29 ≤ m.v 21 → False := by
  intro h alt
  rw [perm053 m, perm052 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c536 (m : Model) : m.q 157 < 1 → m.v 21 ≤ m.v 29 → False := by
  intro h alt
  rw [perm052 m, perm053 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c539 (m : Model) : 1 < m.q 157 → m.v 29 ≤ m.v 19 → False := by
  intro h alt
  rw [perm035 m, perm032 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c540 (m : Model) : m.q 157 < 1 → m.v 19 ≤ m.v 29 → False := by
  intro h alt
  rw [perm032 m, perm035 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c541 (m : Model) : m.q 157 = 1 → ¬ m.v 19 ≤ m.v 29 → False := by
  intro h alt
  rw [perm032 m, perm035 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c543 (m : Model) : 1 < m.q 157 → m.v 21 ≤ m.v 19 → False := by
  intro h alt
  rw [perm025 m, perm023 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c544 (m : Model) : m.q 157 < 1 → m.v 19 ≤ m.v 21 → False := by
  intro h alt
  rw [perm023 m, perm025 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c545 (m : Model) : m.q 157 = 1 → ¬ m.v 19 ≤ m.v 21 → False := by
  intro h alt
  rw [perm023 m, perm025 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c547 (m : Model) : ¬ 1 < m.q 158 → ¬ m.q 158 < 1 → ¬ m.q 158 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c549 (m : Model) : 1 < m.q 158 → m.q 158 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c550 (m : Model) : m.q 158 < 1 → m.q 158 = 1 → False := by
  intro h g
  exact h.ne g

theorem c551 (m : Model) : ¬ m.q 158 < 1 → ¬ 1 < m.q 670 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c553 (m : Model) : ¬ m.q 158 < 1 → ¬ 1 < m.q 166 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c555 (m : Model) : ¬ m.q 158 < 1 → ¬ 1 < m.q 159 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c556 (m : Model) : 1 < m.q 158 → ¬ 1 < m.q 159 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (6 : Fin 8) ≤ 7))

theorem c558 (m : Model) : m.q 158 < 1 → m.v 30 ≤ m.v 158 → False := by
  intro h alt
  rw [perm360 m, perm362 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c559 (m : Model) : m.q 158 = 1 → ¬ m.v 30 ≤ m.v 158 → False := by
  intro h alt
  rw [perm360 m, perm362 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c560 (m : Model) : m.q 158 = 1 → ¬ m.v 158 ≤ m.v 30 → False := by
  intro h alt
  rw [perm362 m, perm360 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c562 (m : Model) : m.q 158 < 1 → m.v 22 ≤ m.v 158 → False := by
  intro h alt
  rw [perm260 m, perm263 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c563 (m : Model) : m.q 158 = 1 → ¬ m.v 22 ≤ m.v 158 → False := by
  intro h alt
  rw [perm260 m, perm263 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c565 (m : Model) : 1 < m.q 158 → m.v 158 ≤ m.v 19 → False := by
  intro h alt
  rw [perm236 m, perm230 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c566 (m : Model) : m.q 158 < 1 → m.v 19 ≤ m.v 158 → False := by
  intro h alt
  rw [perm230 m, perm236 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c567 (m : Model) : m.q 158 = 1 → ¬ m.v 19 ≤ m.v 158 → False := by
  intro h alt
  rw [perm230 m, perm236 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c570 (m : Model) : m.q 158 < 1 → m.v 22 ≤ m.v 30 → False := by
  intro h alt
  rw [perm062 m, perm063 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c573 (m : Model) : 1 < m.q 158 → m.v 30 ≤ m.v 19 → False := by
  intro h alt
  rw [perm036 m, perm032 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c574 (m : Model) : m.q 158 < 1 → m.v 19 ≤ m.v 30 → False := by
  intro h alt
  rw [perm032 m, perm036 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c577 (m : Model) : 1 < m.q 158 → m.v 22 ≤ m.v 19 → False := by
  intro h alt
  rw [perm026 m, perm023 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c578 (m : Model) : m.q 158 < 1 → m.v 19 ≤ m.v 22 → False := by
  intro h alt
  rw [perm023 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c579 (m : Model) : m.q 158 = 1 → ¬ m.v 19 ≤ m.v 22 → False := by
  intro h alt
  rw [perm023 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge


end RectangularCircumradii.Signed.GPEight
