import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c352 (m : Model) : m.q 102 < 1 → m.v 12 ≤ m.v 14 → False := by
  intro h alt
  rw [perm014 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c355 (m : Model) : ¬ 1 < m.q 103 → ¬ m.q 103 < 1 → ¬ m.q 103 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c358 (m : Model) : m.q 103 < 1 → m.q 103 = 1 → False := by
  intro h g
  exact h.ne g

theorem c359 (m : Model) : ¬ m.q 103 < 1 → ¬ 1 < m.q 167 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c360 (m : Model) : 1 < m.q 103 → ¬ 1 < m.q 167 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (7 : Fin 8) ≤ 7))

theorem c361 (m : Model) : ¬ m.q 103 < 1 → ¬ 1 < m.q 111 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c362 (m : Model) : 1 < m.q 103 → ¬ 1 < m.q 111 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (4 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c363 (m : Model) : 1 < m.q 103 → m.v 103 ≤ m.v 39 → False := by
  intro h alt
  rw [perm471 m, perm470 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c364 (m : Model) : m.q 103 < 1 → m.v 39 ≤ m.v 103 → False := by
  intro h alt
  rw [perm470 m, perm471 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c365 (m : Model) : m.q 103 = 1 → ¬ m.v 39 ≤ m.v 103 → False := by
  intro h alt
  rw [perm470 m, perm471 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c367 (m : Model) : 1 < m.q 103 → m.v 103 ≤ m.v 15 → False := by
  intro h alt
  rw [perm174 m, perm170 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c369 (m : Model) : m.q 103 = 1 → ¬ m.v 15 ≤ m.v 103 → False := by
  intro h alt
  rw [perm170 m, perm174 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c371 (m : Model) : 1 < m.q 103 → m.v 103 ≤ m.v 12 → False := by
  intro h alt
  rw [perm147 m, perm140 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c372 (m : Model) : m.q 103 < 1 → m.v 12 ≤ m.v 103 → False := by
  intro h alt
  rw [perm140 m, perm147 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c373 (m : Model) : m.q 103 = 1 → ¬ m.v 12 ≤ m.v 103 → False := by
  intro h alt
  rw [perm140 m, perm147 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c375 (m : Model) : 1 < m.q 103 → m.v 39 ≤ m.v 15 → False := by
  intro h alt
  rw [perm074 m, perm071 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c376 (m : Model) : m.q 103 < 1 → m.v 15 ≤ m.v 39 → False := by
  intro h alt
  rw [perm071 m, perm074 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c377 (m : Model) : m.q 103 = 1 → ¬ m.v 15 ≤ m.v 39 → False := by
  intro h alt
  rw [perm071 m, perm074 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c378 (m : Model) : m.q 103 = 1 → ¬ m.v 39 ≤ m.v 15 → False := by
  intro h alt
  rw [perm074 m, perm071 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c379 (m : Model) : 1 < m.q 103 → m.v 39 ≤ m.v 12 → False := by
  intro h alt
  rw [perm047 m, perm041 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c380 (m : Model) : m.q 103 < 1 → m.v 12 ≤ m.v 39 → False := by
  intro h alt
  rw [perm041 m, perm047 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c381 (m : Model) : m.q 103 = 1 → ¬ m.v 12 ≤ m.v 39 → False := by
  intro h alt
  rw [perm041 m, perm047 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c384 (m : Model) : m.q 103 < 1 → m.v 12 ≤ m.v 15 → False := by
  intro h alt
  rw [perm014 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c387 (m : Model) : ¬ 1 < m.q 110 → ¬ m.q 110 < 1 → ¬ m.q 110 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c390 (m : Model) : m.q 110 < 1 → m.q 110 = 1 → False := by
  intro h g
  exact h.ne g

theorem c391 (m : Model) : ¬ m.q 110 < 1 → ¬ 1 < m.q 174 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c392 (m : Model) : 1 < m.q 110 → ¬ 1 < m.q 174 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6))

theorem c393 (m : Model) : ¬ m.q 110 < 1 → ¬ 1 < m.q 111 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c394 (m : Model) : 1 < m.q 110 → ¬ 1 < m.q 111 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c395 (m : Model) : 1 < m.q 110 → m.v 110 ≤ m.v 46 → False := by
  intro h alt
  rw [perm561 m, perm560 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c396 (m : Model) : m.q 110 < 1 → m.v 46 ≤ m.v 110 → False := by
  intro h alt
  rw [perm560 m, perm561 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c400 (m : Model) : m.q 110 < 1 → m.v 14 ≤ m.v 110 → False := by
  intro h alt
  rw [perm160 m, perm165 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c401 (m : Model) : m.q 110 = 1 → ¬ m.v 14 ≤ m.v 110 → False := by
  intro h alt
  rw [perm160 m, perm165 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c403 (m : Model) : 1 < m.q 110 → m.v 110 ≤ m.v 13 → False := by
  intro h alt
  rw [perm156 m, perm150 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c405 (m : Model) : m.q 110 = 1 → ¬ m.v 13 ≤ m.v 110 → False := by
  intro h alt
  rw [perm150 m, perm156 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c408 (m : Model) : m.q 110 < 1 → m.v 14 ≤ m.v 46 → False := by
  intro h alt
  rw [perm061 m, perm065 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c409 (m : Model) : m.q 110 = 1 → ¬ m.v 14 ≤ m.v 46 → False := by
  intro h alt
  rw [perm061 m, perm065 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c410 (m : Model) : m.q 110 = 1 → ¬ m.v 46 ≤ m.v 14 → False := by
  intro h alt
  rw [perm065 m, perm061 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c411 (m : Model) : 1 < m.q 110 → m.v 46 ≤ m.v 13 → False := by
  intro h alt
  rw [perm056 m, perm051 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c412 (m : Model) : m.q 110 < 1 → m.v 13 ≤ m.v 46 → False := by
  intro h alt
  rw [perm051 m, perm056 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c413 (m : Model) : m.q 110 = 1 → ¬ m.v 13 ≤ m.v 46 → False := by
  intro h alt
  rw [perm051 m, perm056 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c415 (m : Model) : 1 < m.q 110 → m.v 14 ≤ m.v 13 → False := by
  intro h alt
  rw [perm016 m, perm015 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c416 (m : Model) : m.q 110 < 1 → m.v 13 ≤ m.v 14 → False := by
  intro h alt
  rw [perm015 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c417 (m : Model) : m.q 110 = 1 → ¬ m.v 13 ≤ m.v 14 → False := by
  intro h alt
  rw [perm015 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c419 (m : Model) : ¬ 1 < m.q 111 → ¬ m.q 111 < 1 → ¬ m.q 111 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c422 (m : Model) : m.q 111 < 1 → m.q 111 = 1 → False := by
  intro h g
  exact h.ne g

theorem c423 (m : Model) : ¬ m.q 111 < 1 → ¬ 1 < m.q 175 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c424 (m : Model) : 1 < m.q 111 → ¬ 1 < m.q 175 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c425 (m : Model) : ¬ m.q 111 < 1 → ¬ 1 < m.q 119 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c426 (m : Model) : 1 < m.q 111 → ¬ 1 < m.q 119 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c427 (m : Model) : 1 < m.q 111 → m.v 111 ≤ m.v 47 → False := by
  intro h alt
  rw [perm571 m, perm570 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c428 (m : Model) : m.q 111 < 1 → m.v 47 ≤ m.v 111 → False := by
  intro h alt
  rw [perm570 m, perm571 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c429 (m : Model) : m.q 111 = 1 → ¬ m.v 47 ≤ m.v 111 → False := by
  intro h alt
  rw [perm570 m, perm571 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c431 (m : Model) : 1 < m.q 111 → m.v 111 ≤ m.v 15 → False := by
  intro h alt
  rw [perm175 m, perm170 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c432 (m : Model) : m.q 111 < 1 → m.v 15 ≤ m.v 111 → False := by
  intro h alt
  rw [perm170 m, perm175 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c433 (m : Model) : m.q 111 = 1 → ¬ m.v 15 ≤ m.v 111 → False := by
  intro h alt
  rw [perm170 m, perm175 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c435 (m : Model) : 1 < m.q 111 → m.v 111 ≤ m.v 13 → False := by
  intro h alt
  rw [perm157 m, perm150 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c436 (m : Model) : m.q 111 < 1 → m.v 13 ≤ m.v 111 → False := by
  intro h alt
  rw [perm150 m, perm157 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c437 (m : Model) : m.q 111 = 1 → ¬ m.v 13 ≤ m.v 111 → False := by
  intro h alt
  rw [perm150 m, perm157 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c440 (m : Model) : m.q 111 < 1 → m.v 15 ≤ m.v 47 → False := by
  intro h alt
  rw [perm071 m, perm075 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c442 (m : Model) : m.q 111 = 1 → ¬ m.v 47 ≤ m.v 15 → False := by
  intro h alt
  rw [perm075 m, perm071 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c443 (m : Model) : 1 < m.q 111 → m.v 47 ≤ m.v 13 → False := by
  intro h alt
  rw [perm057 m, perm051 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c444 (m : Model) : m.q 111 < 1 → m.v 13 ≤ m.v 47 → False := by
  intro h alt
  rw [perm051 m, perm057 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c445 (m : Model) : m.q 111 = 1 → ¬ m.v 13 ≤ m.v 47 → False := by
  intro h alt
  rw [perm051 m, perm057 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c447 (m : Model) : 1 < m.q 111 → m.v 15 ≤ m.v 13 → False := by
  intro h alt
  rw [perm017 m, perm015 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c448 (m : Model) : m.q 111 < 1 → m.v 13 ≤ m.v 15 → False := by
  intro h alt
  rw [perm015 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c451 (m : Model) : ¬ 1 < m.q 119 → ¬ m.q 119 < 1 → ¬ m.q 119 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c453 (m : Model) : 1 < m.q 119 → m.q 119 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c454 (m : Model) : m.q 119 < 1 → m.q 119 = 1 → False := by
  intro h g
  exact h.ne g

theorem c455 (m : Model) : ¬ m.q 119 < 1 → ¬ 1 < m.q 183 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity


end RectangularCircumradii.Signed.GPEight
