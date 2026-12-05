import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c668 (m : Model) : m.q 166 < 1 → m.v 20 ≤ m.v 166 → False := by
  intro h alt
  rw [perm240 m, perm246 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c669 (m : Model) : m.q 166 = 1 → ¬ m.v 20 ≤ m.v 166 → False := by
  intro h alt
  rw [perm240 m, perm246 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c671 (m : Model) : 1 < m.q 166 → m.v 38 ≤ m.v 22 → False := by
  intro h alt
  rw [perm064 m, perm062 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c672 (m : Model) : m.q 166 < 1 → m.v 22 ≤ m.v 38 → False := by
  intro h alt
  rw [perm062 m, perm064 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c674 (m : Model) : m.q 166 = 1 → ¬ m.v 38 ≤ m.v 22 → False := by
  intro h alt
  rw [perm064 m, perm062 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c675 (m : Model) : 1 < m.q 166 → m.v 38 ≤ m.v 20 → False := by
  intro h alt
  rw [perm046 m, perm042 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c676 (m : Model) : m.q 166 < 1 → m.v 20 ≤ m.v 38 → False := by
  intro h alt
  rw [perm042 m, perm046 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c679 (m : Model) : 1 < m.q 166 → m.v 22 ≤ m.v 20 → False := by
  intro h alt
  rw [perm026 m, perm024 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c680 (m : Model) : m.q 166 < 1 → m.v 20 ≤ m.v 22 → False := by
  intro h alt
  rw [perm024 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c683 (m : Model) : ¬ 1 < m.q 167 → ¬ m.q 167 < 1 → ¬ m.q 167 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c684 (m : Model) : 1 < m.q 167 → m.q 167 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c685 (m : Model) : 1 < m.q 167 → m.q 167 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c686 (m : Model) : m.q 167 < 1 → m.q 167 = 1 → False := by
  intro h g
  exact h.ne g

theorem c689 (m : Model) : ¬ m.q 167 < 1 → ¬ 1 < m.q 231 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c690 (m : Model) : 1 < m.q 167 → ¬ 1 < m.q 231 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c691 (m : Model) : ¬ m.q 167 < 1 → ¬ 1 < m.q 175 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c692 (m : Model) : 1 < m.q 167 → ¬ 1 < m.q 175 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c693 (m : Model) : 1 < m.q 167 → m.v 167 ≤ m.v 39 → False := by
  intro h alt
  rw [perm472 m, perm470 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c694 (m : Model) : m.q 167 < 1 → m.v 39 ≤ m.v 167 → False := by
  intro h alt
  rw [perm470 m, perm472 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c696 (m : Model) : m.q 167 = 1 → ¬ m.v 167 ≤ m.v 39 → False := by
  intro h alt
  rw [perm472 m, perm470 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c697 (m : Model) : 1 < m.q 167 → m.v 167 ≤ m.v 23 → False := by
  intro h alt
  rw [perm274 m, perm270 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c698 (m : Model) : m.q 167 < 1 → m.v 23 ≤ m.v 167 → False := by
  intro h alt
  rw [perm270 m, perm274 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c699 (m : Model) : m.q 167 = 1 → ¬ m.v 23 ≤ m.v 167 → False := by
  intro h alt
  rw [perm270 m, perm274 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c701 (m : Model) : 1 < m.q 167 → m.v 167 ≤ m.v 20 → False := by
  intro h alt
  rw [perm247 m, perm240 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c702 (m : Model) : m.q 167 < 1 → m.v 20 ≤ m.v 167 → False := by
  intro h alt
  rw [perm240 m, perm247 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c703 (m : Model) : m.q 167 = 1 → ¬ m.v 20 ≤ m.v 167 → False := by
  intro h alt
  rw [perm240 m, perm247 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c705 (m : Model) : 1 < m.q 167 → m.v 39 ≤ m.v 23 → False := by
  intro h alt
  rw [perm074 m, perm072 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c706 (m : Model) : m.q 167 < 1 → m.v 23 ≤ m.v 39 → False := by
  intro h alt
  rw [perm072 m, perm074 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c708 (m : Model) : m.q 167 = 1 → ¬ m.v 39 ≤ m.v 23 → False := by
  intro h alt
  rw [perm074 m, perm072 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c709 (m : Model) : 1 < m.q 167 → m.v 39 ≤ m.v 20 → False := by
  intro h alt
  rw [perm047 m, perm042 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c710 (m : Model) : m.q 167 < 1 → m.v 20 ≤ m.v 39 → False := by
  intro h alt
  rw [perm042 m, perm047 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c711 (m : Model) : m.q 167 = 1 → ¬ m.v 20 ≤ m.v 39 → False := by
  intro h alt
  rw [perm042 m, perm047 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c713 (m : Model) : 1 < m.q 167 → m.v 23 ≤ m.v 20 → False := by
  intro h alt
  rw [perm027 m, perm024 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c714 (m : Model) : m.q 167 < 1 → m.v 20 ≤ m.v 23 → False := by
  intro h alt
  rw [perm024 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c715 (m : Model) : m.q 167 = 1 → ¬ m.v 20 ≤ m.v 23 → False := by
  intro h alt
  rw [perm024 m, perm027 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c717 (m : Model) : ¬ 1 < m.q 174 → ¬ m.q 174 < 1 → ¬ m.q 174 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c719 (m : Model) : 1 < m.q 174 → m.q 174 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c720 (m : Model) : m.q 174 < 1 → m.q 174 = 1 → False := by
  intro h g
  exact h.ne g

theorem c721 (m : Model) : ¬ m.q 174 < 1 → ¬ 1 < m.q 686 → False := by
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

theorem c723 (m : Model) : ¬ m.q 174 < 1 → ¬ 1 < m.q 238 → False := by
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

theorem c724 (m : Model) : 1 < m.q 174 → ¬ 1 < m.q 238 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c725 (m : Model) : ¬ m.q 174 < 1 → ¬ 1 < m.q 175 → False := by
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

theorem c726 (m : Model) : 1 < m.q 174 → ¬ 1 < m.q 175 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c727 (m : Model) : 1 < m.q 174 → m.v 174 ≤ m.v 46 → False := by
  intro h alt
  rw [perm562 m, perm560 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c728 (m : Model) : m.q 174 < 1 → m.v 46 ≤ m.v 174 → False := by
  intro h alt
  rw [perm560 m, perm562 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c729 (m : Model) : m.q 174 = 1 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro h alt
  rw [perm560 m, perm562 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c730 (m : Model) : m.q 174 = 1 → ¬ m.v 174 ≤ m.v 46 → False := by
  intro h alt
  rw [perm562 m, perm560 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c731 (m : Model) : 1 < m.q 174 → m.v 174 ≤ m.v 22 → False := by
  intro h alt
  rw [perm265 m, perm260 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c732 (m : Model) : m.q 174 < 1 → m.v 22 ≤ m.v 174 → False := by
  intro h alt
  rw [perm260 m, perm265 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c733 (m : Model) : m.q 174 = 1 → ¬ m.v 22 ≤ m.v 174 → False := by
  intro h alt
  rw [perm260 m, perm265 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c735 (m : Model) : 1 < m.q 174 → m.v 174 ≤ m.v 21 → False := by
  intro h alt
  rw [perm256 m, perm250 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c736 (m : Model) : m.q 174 < 1 → m.v 21 ≤ m.v 174 → False := by
  intro h alt
  rw [perm250 m, perm256 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c739 (m : Model) : 1 < m.q 174 → m.v 46 ≤ m.v 22 → False := by
  intro h alt
  rw [perm065 m, perm062 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c740 (m : Model) : m.q 174 < 1 → m.v 22 ≤ m.v 46 → False := by
  intro h alt
  rw [perm062 m, perm065 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c741 (m : Model) : m.q 174 = 1 → ¬ m.v 22 ≤ m.v 46 → False := by
  intro h alt
  rw [perm062 m, perm065 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c742 (m : Model) : m.q 174 = 1 → ¬ m.v 46 ≤ m.v 22 → False := by
  intro h alt
  rw [perm065 m, perm062 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c743 (m : Model) : 1 < m.q 174 → m.v 46 ≤ m.v 21 → False := by
  intro h alt
  rw [perm056 m, perm052 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c744 (m : Model) : m.q 174 < 1 → m.v 21 ≤ m.v 46 → False := by
  intro h alt
  rw [perm052 m, perm056 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c745 (m : Model) : m.q 174 = 1 → ¬ m.v 21 ≤ m.v 46 → False := by
  intro h alt
  rw [perm052 m, perm056 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c746 (m : Model) : m.q 174 = 1 → ¬ m.v 46 ≤ m.v 21 → False := by
  intro h alt
  rw [perm056 m, perm052 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c747 (m : Model) : 1 < m.q 174 → m.v 22 ≤ m.v 21 → False := by
  intro h alt
  rw [perm026 m, perm025 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c748 (m : Model) : m.q 174 < 1 → m.v 21 ≤ m.v 22 → False := by
  intro h alt
  rw [perm025 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c749 (m : Model) : m.q 174 = 1 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro h alt
  rw [perm025 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c750 (m : Model) : m.q 174 = 1 → ¬ m.v 22 ≤ m.v 21 → False := by
  intro h alt
  rw [perm026 m, perm025 m] at alt
  change m.x 0 * m.x 2 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c751 (m : Model) : ¬ 1 < m.q 175 → ¬ m.q 175 < 1 → ¬ m.q 175 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c752 (m : Model) : 1 < m.q 175 → m.q 175 < 1 → False := by
  intro h g
  exact h.asymm g

theorem c753 (m : Model) : 1 < m.q 175 → m.q 175 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c754 (m : Model) : m.q 175 < 1 → m.q 175 = 1 → False := by
  intro h g
  exact h.ne g

theorem c755 (m : Model) : ¬ m.q 175 < 1 → ¬ 1 < m.q 687 → False := by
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

theorem c756 (m : Model) : 1 < m.q 175 → ¬ 1 < m.q 687 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))


end RectangularCircumradii.Signed.GPEight
