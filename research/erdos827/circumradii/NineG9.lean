import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2485 (m : Model) : m.q 1023 = 1 → ¬ m.v 114 ≤ m.v 132 → False := by
  intro h alt
  rw [perm163 m, perm165 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2487 (m : Model) : 1 < m.q 1023 → m.v 132 ≤ m.v 113 → False := by
  intro h alt
  rw [perm156 m, perm153 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2488 (m : Model) : m.q 1023 < 1 → m.v 113 ≤ m.v 132 → False := by
  intro h alt
  rw [perm153 m, perm156 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2489 (m : Model) : m.q 1023 = 1 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro h alt
  rw [perm153 m, perm156 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2491 (m : Model) : 1 < m.q 1023 → m.v 114 ≤ m.v 113 → False := by
  intro h alt
  rw [perm136 m, perm135 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2492 (m : Model) : m.q 1023 < 1 → m.v 113 ≤ m.v 114 → False := by
  intro h alt
  rw [perm135 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2493 (m : Model) : m.q 1023 = 1 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro h alt
  rw [perm135 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2497 (m : Model) : 1 < m.q 1024 → m.q 1024 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2498 (m : Model) : m.q 1024 < 1 → m.q 1024 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2501 (m : Model) : ¬ m.q 1024 < 1 → ¬ 1 < m.q 1105 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2504 (m : Model) : 1 < m.q 1024 → ¬ 1 < m.q 1033 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c2505 (m : Model) : ¬ m.q 1024 < 1 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2506 (m : Model) : 1 < m.q 1024 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c2507 (m : Model) : 1 < m.q 1024 → m.v 295 ≤ m.v 133 → False := by
  intro h alt
  rw [perm573 m, perm571 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2508 (m : Model) : m.q 1024 < 1 → m.v 133 ≤ m.v 295 → False := by
  intro h alt
  rw [perm571 m, perm573 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2511 (m : Model) : 1 < m.q 1024 → m.v 295 ≤ m.v 115 → False := by
  intro h alt
  rw [perm375 m, perm371 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2512 (m : Model) : m.q 1024 < 1 → m.v 115 ≤ m.v 295 → False := by
  intro h alt
  rw [perm371 m, perm375 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2519 (m : Model) : 1 < m.q 1024 → m.v 133 ≤ m.v 115 → False := by
  intro h alt
  rw [perm175 m, perm173 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2520 (m : Model) : m.q 1024 < 1 → m.v 115 ≤ m.v 133 → False := by
  intro h alt
  rw [perm173 m, perm175 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2523 (m : Model) : 1 < m.q 1024 → m.v 133 ≤ m.v 113 → False := by
  intro h alt
  rw [perm157 m, perm153 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2528 (m : Model) : m.q 1024 < 1 → m.v 113 ≤ m.v 115 → False := by
  intro h alt
  rw [perm135 m, perm137 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2531 (m : Model) : ¬ 1 < m.q 1025 → ¬ m.q 1025 < 1 → ¬ m.q 1025 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2533 (m : Model) : 1 < m.q 1025 → m.q 1025 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2534 (m : Model) : m.q 1025 < 1 → m.q 1025 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2535 (m : Model) : ¬ m.q 1025 < 1 → ¬ 1 < m.q 1754 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2538 (m : Model) : 1 < m.q 1025 → ¬ 1 < m.q 1106 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (8 : Fin 9) ≤ 8))

theorem c2539 (m : Model) : ¬ m.q 1025 < 1 → ¬ 1 < m.q 1034 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2540 (m : Model) : 1 < m.q 1025 → ¬ 1 < m.q 1034 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c2541 (m : Model) : 1 < m.q 1025 → m.v 296 ≤ m.v 134 → False := by
  intro h alt
  rw [perm583 m, perm581 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2543 (m : Model) : m.q 1025 = 1 → ¬ m.v 134 ≤ m.v 296 → False := by
  intro h alt
  rw [perm581 m, perm583 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 8) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2544 (m : Model) : m.q 1025 = 1 → ¬ m.v 296 ≤ m.v 134 → False := by
  intro h alt
  rw [perm583 m, perm581 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 8) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2545 (m : Model) : 1 < m.q 1025 → m.v 296 ≤ m.v 116 → False := by
  intro h alt
  rw [perm385 m, perm381 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2547 (m : Model) : m.q 1025 = 1 → ¬ m.v 116 ≤ m.v 296 → False := by
  intro h alt
  rw [perm381 m, perm385 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 8) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2548 (m : Model) : m.q 1025 = 1 → ¬ m.v 296 ≤ m.v 116 → False := by
  intro h alt
  rw [perm385 m, perm381 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 8) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2549 (m : Model) : 1 < m.q 1025 → m.v 296 ≤ m.v 113 → False := by
  intro h alt
  rw [perm358 m, perm351 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2550 (m : Model) : m.q 1025 < 1 → m.v 113 ≤ m.v 296 → False := by
  intro h alt
  rw [perm351 m, perm358 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2551 (m : Model) : m.q 1025 = 1 → ¬ m.v 113 ≤ m.v 296 → False := by
  intro h alt
  rw [perm351 m, perm358 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2552 (m : Model) : m.q 1025 = 1 → ¬ m.v 296 ≤ m.v 113 → False := by
  intro h alt
  rw [perm358 m, perm351 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2553 (m : Model) : 1 < m.q 1025 → m.v 134 ≤ m.v 116 → False := by
  intro h alt
  rw [perm185 m, perm183 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2554 (m : Model) : m.q 1025 < 1 → m.v 116 ≤ m.v 134 → False := by
  intro h alt
  rw [perm183 m, perm185 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2556 (m : Model) : m.q 1025 = 1 → ¬ m.v 134 ≤ m.v 116 → False := by
  intro h alt
  rw [perm185 m, perm183 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 8) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2557 (m : Model) : 1 < m.q 1025 → m.v 134 ≤ m.v 113 → False := by
  intro h alt
  rw [perm158 m, perm153 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2560 (m : Model) : m.q 1025 = 1 → ¬ m.v 134 ≤ m.v 113 → False := by
  intro h alt
  rw [perm158 m, perm153 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2562 (m : Model) : m.q 1025 < 1 → m.v 113 ≤ m.v 116 → False := by
  intro h alt
  rw [perm135 m, perm138 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2564 (m : Model) : m.q 1025 = 1 → ¬ m.v 116 ≤ m.v 113 → False := by
  intro h alt
  rw [perm138 m, perm135 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2574 (m : Model) : 1 < m.q 1033 → ¬ 1 < m.q 1034 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c2575 (m : Model) : 1 < m.q 1033 → m.v 304 ≤ m.v 142 → False := by
  intro h alt
  rw [perm673 m, perm671 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2599 (m : Model) : ¬ 1 < m.q 1034 → ¬ m.q 1034 < 1 → ¬ m.q 1034 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2601 (m : Model) : 1 < m.q 1034 → m.q 1034 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2605 (m : Model) : ¬ m.q 1034 < 1 → ¬ 1 < m.q 1115 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2606 (m : Model) : 1 < m.q 1034 → ¬ 1 < m.q 1115 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c2608 (m : Model) : 1 < m.q 1034 → ¬ 1 < m.q 1043 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c2609 (m : Model) : 1 < m.q 1034 → m.v 305 ≤ m.v 143 → False := by
  intro h alt
  rw [perm683 m, perm681 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2614 (m : Model) : m.q 1034 < 1 → m.v 116 ≤ m.v 305 → False := by
  intro h alt
  rw [perm381 m, perm386 m] at alt
  change m.x 1 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2618 (m : Model) : m.q 1034 < 1 → m.v 114 ≤ m.v 305 → False := by
  intro h alt
  rw [perm361 m, perm368 m] at alt
  change m.x 1 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2620 (m : Model) : m.q 1034 = 1 → ¬ m.v 305 ≤ m.v 114 → False := by
  intro h alt
  rw [perm368 m, perm361 m] at alt
  change m.x 1 * m.x 3 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2622 (m : Model) : m.q 1034 < 1 → m.v 116 ≤ m.v 143 → False := by
  intro h alt
  rw [perm183 m, perm186 m] at alt
  change m.x 1 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2629 (m : Model) : 1 < m.q 1034 → m.v 116 ≤ m.v 114 → False := by
  intro h alt
  rw [perm138 m, perm136 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2641 (m : Model) : 1 < m.q 1043 → m.v 314 ≤ m.v 152 → False := by
  intro h alt
  rw [perm783 m, perm781 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 7) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2652 (m : Model) : m.q 1043 = 1 → ¬ m.v 314 ≤ m.v 115 → False := by
  intro h alt
  rw [perm378 m, perm371 m] at alt
  change m.x 1 * m.x 3 * m.x 7 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2661 (m : Model) : 1 < m.q 1043 → m.v 116 ≤ m.v 115 → False := by
  intro h alt
  rw [perm138 m, perm137 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2665 (m : Model) : ¬ 1 < m.q 1104 → ¬ m.q 1104 < 1 → ¬ m.q 1104 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2667 (m : Model) : 1 < m.q 1104 → m.q 1104 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2668 (m : Model) : m.q 1104 < 1 → m.q 1104 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2669 (m : Model) : ¬ m.q 1104 < 1 → ¬ 1 < m.q 1833 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2670 (m : Model) : 1 < m.q 1104 → ¬ 1 < m.q 1833 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c2672 (m : Model) : 1 < m.q 1104 → ¬ 1 < m.q 1105 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7))

theorem c2673 (m : Model) : 1 < m.q 1104 → m.v 375 ≤ m.v 132 → False := by
  intro h alt
  rw [perm564 m, perm561 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2677 (m : Model) : 1 < m.q 1104 → m.v 375 ≤ m.v 123 → False := by
  intro h alt
  rw [perm465 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2678 (m : Model) : m.q 1104 < 1 → m.v 123 ≤ m.v 375 → False := by
  intro h alt
  rw [perm461 m, perm465 m] at alt
  change m.x 1 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
