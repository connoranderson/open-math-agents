import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2681 (m : Model) : 1 < m.q 1104 → m.v 375 ≤ m.v 122 → False := by
  intro h alt
  rw [perm456 m, perm451 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2685 (m : Model) : 1 < m.q 1104 → m.v 132 ≤ m.v 123 → False := by
  intro h alt
  rw [perm165 m, perm164 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2687 (m : Model) : m.q 1104 = 1 → ¬ m.v 123 ≤ m.v 132 → False := by
  intro h alt
  rw [perm164 m, perm165 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2689 (m : Model) : 1 < m.q 1104 → m.v 132 ≤ m.v 122 → False := by
  intro h alt
  rw [perm156 m, perm154 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2693 (m : Model) : 1 < m.q 1104 → m.v 123 ≤ m.v 122 → False := by
  intro h alt
  rw [perm146 m, perm145 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2699 (m : Model) : 1 < m.q 1105 → m.q 1105 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2700 (m : Model) : m.q 1105 < 1 → m.q 1105 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2701 (m : Model) : ¬ m.q 1105 < 1 → ¬ 1 < m.q 1834 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2702 (m : Model) : 1 < m.q 1105 → ¬ 1 < m.q 1834 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 7))

theorem c2704 (m : Model) : 1 < m.q 1105 → ¬ 1 < m.q 1114 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c2706 (m : Model) : 1 < m.q 1105 → ¬ 1 < m.q 1106 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c2707 (m : Model) : 1 < m.q 1105 → m.v 376 ≤ m.v 133 → False := by
  intro h alt
  rw [perm574 m, perm571 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2708 (m : Model) : m.q 1105 < 1 → m.v 133 ≤ m.v 376 → False := by
  intro h alt
  rw [perm571 m, perm574 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2711 (m : Model) : 1 < m.q 1105 → m.v 376 ≤ m.v 124 → False := by
  intro h alt
  rw [perm475 m, perm471 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2712 (m : Model) : m.q 1105 < 1 → m.v 124 ≤ m.v 376 → False := by
  intro h alt
  rw [perm471 m, perm475 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2716 (m : Model) : m.q 1105 < 1 → m.v 122 ≤ m.v 376 → False := by
  intro h alt
  rw [perm451 m, perm457 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2719 (m : Model) : 1 < m.q 1105 → m.v 133 ≤ m.v 124 → False := by
  intro h alt
  rw [perm175 m, perm174 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2723 (m : Model) : 1 < m.q 1105 → m.v 133 ≤ m.v 122 → False := by
  intro h alt
  rw [perm157 m, perm154 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2724 (m : Model) : m.q 1105 < 1 → m.v 122 ≤ m.v 133 → False := by
  intro h alt
  rw [perm154 m, perm157 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2727 (m : Model) : 1 < m.q 1105 → m.v 124 ≤ m.v 122 → False := by
  intro h alt
  rw [perm147 m, perm145 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2728 (m : Model) : m.q 1105 < 1 → m.v 122 ≤ m.v 124 → False := by
  intro h alt
  rw [perm145 m, perm147 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2733 (m : Model) : 1 < m.q 1106 → m.q 1106 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2734 (m : Model) : m.q 1106 < 1 → m.q 1106 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2737 (m : Model) : ¬ m.q 1106 < 1 → ¬ 1 < m.q 1115 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2740 (m : Model) : m.q 1106 < 1 → m.v 134 ≤ m.v 377 → False := by
  intro h alt
  rw [perm581 m, perm584 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2744 (m : Model) : m.q 1106 < 1 → m.v 125 ≤ m.v 377 → False := by
  intro h alt
  rw [perm481 m, perm485 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2748 (m : Model) : m.q 1106 < 1 → m.v 122 ≤ m.v 377 → False := by
  intro h alt
  rw [perm451 m, perm458 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2750 (m : Model) : m.q 1106 = 1 → ¬ m.v 377 ≤ m.v 122 → False := by
  intro h alt
  rw [perm458 m, perm451 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2751 (m : Model) : 1 < m.q 1106 → m.v 134 ≤ m.v 125 → False := by
  intro h alt
  rw [perm185 m, perm184 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2756 (m : Model) : m.q 1106 < 1 → m.v 122 ≤ m.v 134 → False := by
  intro h alt
  rw [perm154 m, perm158 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2760 (m : Model) : m.q 1106 < 1 → m.v 122 ≤ m.v 125 → False := by
  intro h alt
  rw [perm145 m, perm148 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2765 (m : Model) : 1 < m.q 1114 → m.q 1114 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2770 (m : Model) : 1 < m.q 1114 → ¬ 1 < m.q 1195 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c2793 (m : Model) : 1 < m.q 1114 → m.v 124 ≤ m.v 123 → False := by
  intro h alt
  rw [perm147 m, perm146 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2799 (m : Model) : 1 < m.q 1115 → m.q 1115 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2803 (m : Model) : ¬ m.q 1115 < 1 → ¬ 1 < m.q 1196 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2804 (m : Model) : 1 < m.q 1115 → ¬ 1 < m.q 1196 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c2806 (m : Model) : 1 < m.q 1115 → ¬ 1 < m.q 1124 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c2807 (m : Model) : 1 < m.q 1115 → m.v 386 ≤ m.v 143 → False := by
  intro h alt
  rw [perm684 m, perm681 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2808 (m : Model) : m.q 1115 < 1 → m.v 143 ≤ m.v 386 → False := by
  intro h alt
  rw [perm681 m, perm684 m] at alt
  change m.x 1 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2811 (m : Model) : 1 < m.q 1115 → m.v 386 ≤ m.v 125 → False := by
  intro h alt
  rw [perm486 m, perm481 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2812 (m : Model) : m.q 1115 < 1 → m.v 125 ≤ m.v 386 → False := by
  intro h alt
  rw [perm481 m, perm486 m] at alt
  change m.x 1 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2815 (m : Model) : 1 < m.q 1115 → m.v 386 ≤ m.v 123 → False := by
  intro h alt
  rw [perm468 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2816 (m : Model) : m.q 1115 < 1 → m.v 123 ≤ m.v 386 → False := by
  intro h alt
  rw [perm461 m, perm468 m] at alt
  change m.x 1 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2819 (m : Model) : 1 < m.q 1115 → m.v 143 ≤ m.v 125 → False := by
  intro h alt
  rw [perm186 m, perm184 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2823 (m : Model) : 1 < m.q 1115 → m.v 143 ≤ m.v 123 → False := by
  intro h alt
  rw [perm168 m, perm164 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2827 (m : Model) : 1 < m.q 1115 → m.v 125 ≤ m.v 123 → False := by
  intro h alt
  rw [perm148 m, perm146 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2833 (m : Model) : 1 < m.q 1124 → m.q 1124 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2839 (m : Model) : 1 < m.q 1124 → m.v 395 ≤ m.v 152 → False := by
  intro h alt
  rw [perm784 m, perm781 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 7) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2847 (m : Model) : 1 < m.q 1124 → m.v 395 ≤ m.v 124 → False := by
  intro h alt
  rw [perm478 m, perm471 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2851 (m : Model) : 1 < m.q 1124 → m.v 152 ≤ m.v 125 → False := by
  intro h alt
  rw [perm187 m, perm184 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2859 (m : Model) : 1 < m.q 1124 → m.v 125 ≤ m.v 124 → False := by
  intro h alt
  rw [perm148 m, perm147 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2869 (m : Model) : ¬ m.q 1195 < 1 → ¬ 1 < m.q 1196 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 5 * m.x 6 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2882 (m : Model) : m.q 1195 = 1 → ¬ m.v 466 ≤ m.v 132 → False := by
  intro h alt
  rw [perm567 m, perm561 m] at alt
  change m.x 1 * m.x 5 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2883 (m : Model) : 1 < m.q 1195 → m.v 142 ≤ m.v 133 → False := by
  intro h alt
  rw [perm176 m, perm175 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2891 (m : Model) : 1 < m.q 1195 → m.v 133 ≤ m.v 132 → False := by
  intro h alt
  rw [perm157 m, perm156 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2892 (m : Model) : m.q 1195 < 1 → m.v 132 ≤ m.v 133 → False := by
  intro h alt
  rw [perm156 m, perm157 m] at alt
  change m.x 1 * m.x 5 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2897 (m : Model) : 1 < m.q 1196 → m.q 1196 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2902 (m : Model) : 1 < m.q 1196 → ¬ 1 < m.q 1205 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c2903 (m : Model) : 1 < m.q 1196 → m.v 467 ≤ m.v 143 → False := by
  intro h alt
  rw [perm685 m, perm681 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2907 (m : Model) : 1 < m.q 1196 → m.v 467 ≤ m.v 134 → False := by
  intro h alt
  rw [perm586 m, perm581 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2911 (m : Model) : 1 < m.q 1196 → m.v 467 ≤ m.v 132 → False := by
  intro h alt
  rw [perm568 m, perm561 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2915 (m : Model) : 1 < m.q 1196 → m.v 143 ≤ m.v 134 → False := by
  intro h alt
  rw [perm186 m, perm185 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2919 (m : Model) : 1 < m.q 1196 → m.v 143 ≤ m.v 132 → False := by
  intro h alt
  rw [perm168 m, perm165 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2923 (m : Model) : 1 < m.q 1196 → m.v 134 ≤ m.v 132 → False := by
  intro h alt
  rw [perm158 m, perm156 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2929 (m : Model) : 1 < m.q 1205 → m.q 1205 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2934 (m : Model) : 1 < m.q 1205 → ¬ 1 < m.q 1286 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 6 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c2947 (m : Model) : 1 < m.q 1205 → m.v 152 ≤ m.v 134 → False := by
  intro h alt
  rw [perm187 m, perm185 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2955 (m : Model) : 1 < m.q 1205 → m.v 134 ≤ m.v 133 → False := by
  intro h alt
  rw [perm158 m, perm157 m] at alt
  change 1 < m.x 1 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2972 (m : Model) : m.q 1286 = 1 → ¬ m.v 557 ≤ m.v 143 → False := by
  intro h alt
  rw [perm687 m, perm681 m] at alt
  change m.x 1 * m.x 6 * m.x 7 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le


end RectangularCircumradii.Signed.Nine
