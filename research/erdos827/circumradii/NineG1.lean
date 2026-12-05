import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c286 (m : Model) : m.q 114 < 1 → m.v 12 ≤ m.v 15 → False := by
  intro h alt
  rw [perm013 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c297 (m : Model) : ¬ m.q 115 < 1 → ¬ 1 < m.q 116 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c298 (m : Model) : 1 < m.q 115 → ¬ 1 < m.q 116 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (7 : Fin 9) ≤ 8))

theorem c309 (m : Model) : m.q 115 = 1 → ¬ m.v 12 ≤ m.v 115 → False := by
  intro h alt
  rw [perm130 m, perm137 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c312 (m : Model) : m.q 115 < 1 → m.v 16 ≤ m.v 34 → False := by
  intro h alt
  rw [perm071 m, perm073 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c329 (m : Model) : ¬ m.q 116 < 1 → ¬ 1 < m.q 125 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c330 (m : Model) : 1 < m.q 116 → ¬ 1 < m.q 125 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c332 (m : Model) : m.q 116 < 1 → m.v 35 ≤ m.v 116 → False := by
  intro h alt
  rw [perm380 m, perm381 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c339 (m : Model) : 1 < m.q 116 → m.v 116 ≤ m.v 12 → False := by
  intro h alt
  rw [perm138 m, perm130 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c341 (m : Model) : m.q 116 = 1 → ¬ m.v 12 ≤ m.v 116 → False := by
  intro h alt
  rw [perm130 m, perm138 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c344 (m : Model) : m.q 116 < 1 → m.v 17 ≤ m.v 35 → False := by
  intro h alt
  rw [perm081 m, perm083 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c349 (m : Model) : m.q 116 = 1 → ¬ m.v 12 ≤ m.v 35 → False := by
  intro h alt
  rw [perm031 m, perm038 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c358 (m : Model) : m.q 122 < 1 → m.q 122 = 1 → False := by
  intro h g
  exact h.ne g

theorem c359 (m : Model) : ¬ m.q 122 < 1 → ¬ 1 < m.q 203 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c364 (m : Model) : m.q 122 < 1 → m.v 41 ≤ m.v 122 → False := by
  intro h alt
  rw [perm450 m, perm451 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c372 (m : Model) : m.q 122 < 1 → m.v 13 ≤ m.v 122 → False := by
  intro h alt
  rw [perm140 m, perm145 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c380 (m : Model) : m.q 122 < 1 → m.v 13 ≤ m.v 41 → False := by
  intro h alt
  rw [perm041 m, perm045 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c384 (m : Model) : m.q 122 < 1 → m.v 13 ≤ m.v 14 → False := by
  intro h alt
  rw [perm014 m, perm015 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c390 (m : Model) : m.q 123 < 1 → m.q 123 = 1 → False := by
  intro h g
  exact h.ne g

theorem c391 (m : Model) : ¬ m.q 123 < 1 → ¬ 1 < m.q 204 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c392 (m : Model) : 1 < m.q 123 → ¬ 1 < m.q 204 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6))

theorem c393 (m : Model) : ¬ m.q 123 < 1 → ¬ 1 < m.q 132 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c398 (m : Model) : m.q 123 < 1 → m.v 42 ≤ m.v 123 → False := by
  intro h alt
  rw [perm460 m, perm461 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c402 (m : Model) : m.q 123 < 1 → m.v 15 ≤ m.v 123 → False := by
  intro h alt
  rw [perm160 m, perm164 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c407 (m : Model) : m.q 123 = 1 → ¬ m.v 13 ≤ m.v 123 → False := by
  intro h alt
  rw [perm140 m, perm146 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c411 (m : Model) : m.q 123 = 1 → ¬ m.v 15 ≤ m.v 42 → False := by
  intro h alt
  rw [perm061 m, perm064 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c418 (m : Model) : m.q 123 < 1 → m.v 13 ≤ m.v 15 → False := by
  intro h alt
  rw [perm014 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c459 (m : Model) : ¬ m.q 125 < 1 → ¬ 1 < m.q 206 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 4 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c460 (m : Model) : 1 < m.q 125 → ¬ 1 < m.q 206 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c464 (m : Model) : m.q 125 < 1 → m.v 44 ≤ m.v 125 → False := by
  intro h alt
  rw [perm480 m, perm481 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c476 (m : Model) : m.q 125 < 1 → m.v 17 ≤ m.v 44 → False := by
  intro h alt
  rw [perm081 m, perm084 m] at alt
  change m.x 0 * m.x 1 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c487 (m : Model) : ¬ 1 < m.q 132 → ¬ m.q 132 < 1 → ¬ m.q 132 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c490 (m : Model) : m.q 132 < 1 → m.q 132 = 1 → False := by
  intro h g
  exact h.ne g

theorem c491 (m : Model) : ¬ m.q 132 < 1 → ¬ 1 < m.q 213 → False := by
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

theorem c492 (m : Model) : 1 < m.q 132 → ¬ 1 < m.q 213 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 2) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c496 (m : Model) : m.q 132 < 1 → m.v 51 ≤ m.v 132 → False := by
  intro h alt
  rw [perm560 m, perm561 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c500 (m : Model) : m.q 132 < 1 → m.v 15 ≤ m.v 132 → False := by
  intro h alt
  rw [perm160 m, perm165 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c504 (m : Model) : m.q 132 < 1 → m.v 14 ≤ m.v 132 → False := by
  intro h alt
  rw [perm150 m, perm156 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c505 (m : Model) : m.q 132 = 1 → ¬ m.v 14 ≤ m.v 132 → False := by
  intro h alt
  rw [perm150 m, perm156 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c507 (m : Model) : 1 < m.q 132 → m.v 51 ≤ m.v 15 → False := by
  intro h alt
  rw [perm065 m, perm061 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c508 (m : Model) : m.q 132 < 1 → m.v 15 ≤ m.v 51 → False := by
  intro h alt
  rw [perm061 m, perm065 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c509 (m : Model) : m.q 132 = 1 → ¬ m.v 15 ≤ m.v 51 → False := by
  intro h alt
  rw [perm061 m, perm065 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c511 (m : Model) : 1 < m.q 132 → m.v 51 ≤ m.v 14 → False := by
  intro h alt
  rw [perm056 m, perm051 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c512 (m : Model) : m.q 132 < 1 → m.v 14 ≤ m.v 51 → False := by
  intro h alt
  rw [perm051 m, perm056 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c513 (m : Model) : m.q 132 = 1 → ¬ m.v 14 ≤ m.v 51 → False := by
  intro h alt
  rw [perm051 m, perm056 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c516 (m : Model) : m.q 132 < 1 → m.v 14 ≤ m.v 15 → False := by
  intro h alt
  rw [perm015 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c519 (m : Model) : ¬ 1 < m.q 133 → ¬ m.q 133 < 1 → ¬ m.q 133 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c541 (m : Model) : 1 < m.q 133 → m.v 52 ≤ m.v 16 → False := by
  intro h alt
  rw [perm075 m, perm071 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c543 (m : Model) : m.q 133 = 1 → ¬ m.v 16 ≤ m.v 52 → False := by
  intro h alt
  rw [perm071 m, perm075 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c550 (m : Model) : m.q 133 < 1 → m.v 14 ≤ m.v 16 → False := by
  intro h alt
  rw [perm015 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c557 (m : Model) : ¬ m.q 134 < 1 → ¬ 1 < m.q 215 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c566 (m : Model) : m.q 134 < 1 → m.v 17 ≤ m.v 134 → False := by
  intro h alt
  rw [perm180 m, perm185 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c567 (m : Model) : m.q 134 = 1 → ¬ m.v 17 ≤ m.v 134 → False := by
  intro h alt
  rw [perm180 m, perm185 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 8) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c574 (m : Model) : m.q 134 < 1 → m.v 17 ≤ m.v 53 → False := by
  intro h alt
  rw [perm081 m, perm085 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c582 (m : Model) : m.q 134 < 1 → m.v 14 ≤ m.v 17 → False := by
  intro h alt
  rw [perm015 m, perm018 m] at alt
  change m.x 0 * m.x 1 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c585 (m : Model) : ¬ 1 < m.q 142 → ¬ m.q 142 < 1 → ¬ m.q 142 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c605 (m : Model) : 1 < m.q 142 → m.v 61 ≤ m.v 16 → False := by
  intro h alt
  rw [perm076 m, perm071 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c607 (m : Model) : m.q 142 = 1 → ¬ m.v 16 ≤ m.v 61 → False := by
  intro h alt
  rw [perm071 m, perm076 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c614 (m : Model) : m.q 142 < 1 → m.v 15 ≤ m.v 16 → False := by
  intro h alt
  rw [perm016 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c617 (m : Model) : ¬ 1 < m.q 143 → ¬ m.q 143 < 1 → ¬ m.q 143 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c621 (m : Model) : ¬ m.q 143 < 1 → ¬ 1 < m.q 224 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c626 (m : Model) : m.q 143 < 1 → m.v 62 ≤ m.v 143 → False := by
  intro h alt
  rw [perm680 m, perm681 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c628 (m : Model) : m.q 143 = 1 → ¬ m.v 143 ≤ m.v 62 → False := by
  intro h alt
  rw [perm681 m, perm680 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 6) (m.hp 8) (m.hp 0) (m.hp 1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c637 (m : Model) : 1 < m.q 143 → m.v 62 ≤ m.v 17 → False := by
  intro h alt
  rw [perm086 m, perm081 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 8) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c641 (m : Model) : 1 < m.q 143 → m.v 62 ≤ m.v 15 → False := by
  intro h alt
  rw [perm068 m, perm061 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c645 (m : Model) : 1 < m.q 143 → m.v 17 ≤ m.v 15 → False := by
  intro h alt
  rw [perm018 m, perm016 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c646 (m : Model) : m.q 143 < 1 → m.v 15 ≤ m.v 17 → False := by
  intro h alt
  rw [perm016 m, perm018 m] at alt
  change m.x 0 * m.x 1 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c682 (m : Model) : m.q 193 < 1 → m.q 193 = 1 → False := by
  intro h g
  exact h.ne g

theorem c685 (m : Model) : ¬ m.q 193 < 1 → ¬ 1 < m.q 194 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c692 (m : Model) : m.q 193 < 1 → m.v 22 ≤ m.v 193 → False := by
  intro h alt
  rw [perm240 m, perm243 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
