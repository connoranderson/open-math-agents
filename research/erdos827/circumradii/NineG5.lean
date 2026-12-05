import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1402 (m : Model) : m.q 296 < 1 → m.v 53 ≤ m.v 296 → False := by
  intro h alt
  rw [perm580 m, perm583 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 8) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1403 (m : Model) : m.q 296 = 1 → ¬ m.v 53 ≤ m.v 296 → False := by
  intro h alt
  rw [perm580 m, perm583 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 8) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1406 (m : Model) : m.q 296 < 1 → m.v 35 ≤ m.v 296 → False := by
  intro h alt
  rw [perm380 m, perm385 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1410 (m : Model) : m.q 296 < 1 → m.v 32 ≤ m.v 296 → False := by
  intro h alt
  rw [perm350 m, perm358 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1418 (m : Model) : m.q 296 < 1 → m.v 32 ≤ m.v 53 → False := by
  intro h alt
  rw [perm053 m, perm058 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1422 (m : Model) : m.q 296 < 1 → m.v 32 ≤ m.v 35 → False := by
  intro h alt
  rw [perm035 m, perm038 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1447 (m : Model) : 1 < m.q 304 → m.v 61 ≤ m.v 34 → False := by
  intro h alt
  rw [perm076 m, perm073 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1465 (m : Model) : ¬ m.q 305 < 1 → ¬ 1 < m.q 386 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1466 (m : Model) : 1 < m.q 305 → ¬ 1 < m.q 386 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (3 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c1474 (m : Model) : m.q 305 < 1 → m.v 35 ≤ m.v 305 → False := by
  intro h alt
  rw [perm380 m, perm386 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1482 (m : Model) : m.q 305 < 1 → m.v 35 ≤ m.v 62 → False := by
  intro h alt
  rw [perm083 m, perm086 m] at alt
  change m.x 0 * m.x 3 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1525 (m : Model) : ¬ 1 < m.q 375 → ¬ m.q 375 < 1 → ¬ m.q 375 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1527 (m : Model) : 1 < m.q 375 → m.q 375 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1529 (m : Model) : ¬ m.q 375 < 1 → ¬ 1 < m.q 1104 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1531 (m : Model) : ¬ m.q 375 < 1 → ¬ 1 < m.q 376 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1532 (m : Model) : 1 < m.q 375 → ¬ 1 < m.q 376 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7))

theorem c1534 (m : Model) : m.q 375 < 1 → m.v 51 ≤ m.v 375 → False := by
  intro h alt
  rw [perm560 m, perm564 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1535 (m : Model) : m.q 375 = 1 → ¬ m.v 51 ≤ m.v 375 → False := by
  intro h alt
  rw [perm560 m, perm564 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1537 (m : Model) : 1 < m.q 375 → m.v 375 ≤ m.v 42 → False := by
  intro h alt
  rw [perm465 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1538 (m : Model) : m.q 375 < 1 → m.v 42 ≤ m.v 375 → False := by
  intro h alt
  rw [perm460 m, perm465 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1539 (m : Model) : m.q 375 = 1 → ¬ m.v 42 ≤ m.v 375 → False := by
  intro h alt
  rw [perm460 m, perm465 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1542 (m : Model) : m.q 375 < 1 → m.v 41 ≤ m.v 375 → False := by
  intro h alt
  rw [perm450 m, perm456 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1545 (m : Model) : 1 < m.q 375 → m.v 51 ≤ m.v 42 → False := by
  intro h alt
  rw [perm065 m, perm064 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1546 (m : Model) : m.q 375 < 1 → m.v 42 ≤ m.v 51 → False := by
  intro h alt
  rw [perm064 m, perm065 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1547 (m : Model) : m.q 375 = 1 → ¬ m.v 42 ≤ m.v 51 → False := by
  intro h alt
  rw [perm064 m, perm065 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1549 (m : Model) : 1 < m.q 375 → m.v 51 ≤ m.v 41 → False := by
  intro h alt
  rw [perm056 m, perm054 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1550 (m : Model) : m.q 375 < 1 → m.v 41 ≤ m.v 51 → False := by
  intro h alt
  rw [perm054 m, perm056 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1551 (m : Model) : m.q 375 = 1 → ¬ m.v 41 ≤ m.v 51 → False := by
  intro h alt
  rw [perm054 m, perm056 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1553 (m : Model) : 1 < m.q 375 → m.v 42 ≤ m.v 41 → False := by
  intro h alt
  rw [perm046 m, perm045 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1554 (m : Model) : m.q 375 < 1 → m.v 41 ≤ m.v 42 → False := by
  intro h alt
  rw [perm045 m, perm046 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1555 (m : Model) : m.q 375 = 1 → ¬ m.v 41 ≤ m.v 42 → False := by
  intro h alt
  rw [perm045 m, perm046 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1559 (m : Model) : 1 < m.q 376 → m.q 376 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1560 (m : Model) : m.q 376 < 1 → m.q 376 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1561 (m : Model) : ¬ m.q 376 < 1 → ¬ 1 < m.q 1105 → False := by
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

theorem c1562 (m : Model) : 1 < m.q 376 → ¬ 1 < m.q 1105 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 7))

theorem c1564 (m : Model) : 1 < m.q 376 → ¬ 1 < m.q 385 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c1566 (m : Model) : 1 < m.q 376 → ¬ 1 < m.q 377 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c1568 (m : Model) : m.q 376 < 1 → m.v 52 ≤ m.v 376 → False := by
  intro h alt
  rw [perm570 m, perm574 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1572 (m : Model) : m.q 376 < 1 → m.v 43 ≤ m.v 376 → False := by
  intro h alt
  rw [perm470 m, perm475 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1579 (m : Model) : 1 < m.q 376 → m.v 52 ≤ m.v 43 → False := by
  intro h alt
  rw [perm075 m, perm074 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1587 (m : Model) : 1 < m.q 376 → m.v 43 ≤ m.v 41 → False := by
  intro h alt
  rw [perm047 m, perm045 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1594 (m : Model) : m.q 377 < 1 → m.q 377 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1597 (m : Model) : ¬ m.q 377 < 1 → ¬ 1 < m.q 386 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1600 (m : Model) : m.q 377 < 1 → m.v 53 ≤ m.v 377 → False := by
  intro h alt
  rw [perm580 m, perm584 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 8) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1601 (m : Model) : m.q 377 = 1 → ¬ m.v 53 ≤ m.v 377 → False := by
  intro h alt
  rw [perm580 m, perm584 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 5) (m.hp 8) (m.hp 0) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1608 (m : Model) : m.q 377 < 1 → m.v 41 ≤ m.v 377 → False := by
  intro h alt
  rw [perm450 m, perm458 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1611 (m : Model) : 1 < m.q 377 → m.v 53 ≤ m.v 44 → False := by
  intro h alt
  rw [perm085 m, perm084 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 8) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1615 (m : Model) : 1 < m.q 377 → m.v 53 ≤ m.v 41 → False := by
  intro h alt
  rw [perm058 m, perm054 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1616 (m : Model) : m.q 377 < 1 → m.v 41 ≤ m.v 53 → False := by
  intro h alt
  rw [perm054 m, perm058 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1619 (m : Model) : 1 < m.q 377 → m.v 44 ≤ m.v 41 → False := by
  intro h alt
  rw [perm048 m, perm045 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1620 (m : Model) : m.q 377 < 1 → m.v 41 ≤ m.v 44 → False := by
  intro h alt
  rw [perm045 m, perm048 m] at alt
  change m.x 0 * m.x 4 * m.x 5 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1632 (m : Model) : 1 < m.q 385 → ¬ 1 < m.q 386 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c1653 (m : Model) : 1 < m.q 385 → m.v 43 ≤ m.v 42 → False := by
  intro h alt
  rw [perm047 m, perm046 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1661 (m : Model) : ¬ m.q 386 < 1 → ¬ 1 < m.q 1115 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1662 (m : Model) : 1 < m.q 386 → ¬ 1 < m.q 1115 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c1663 (m : Model) : ¬ m.q 386 < 1 → ¬ 1 < m.q 467 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1664 (m : Model) : 1 < m.q 386 → ¬ 1 < m.q 467 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c1666 (m : Model) : 1 < m.q 386 → ¬ 1 < m.q 395 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c1668 (m : Model) : m.q 386 < 1 → m.v 62 ≤ m.v 386 → False := by
  intro h alt
  rw [perm680 m, perm684 m] at alt
  change m.x 0 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 8) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1672 (m : Model) : m.q 386 < 1 → m.v 44 ≤ m.v 386 → False := by
  intro h alt
  rw [perm480 m, perm486 m] at alt
  change m.x 0 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1675 (m : Model) : 1 < m.q 386 → m.v 386 ≤ m.v 42 → False := by
  intro h alt
  rw [perm468 m, perm460 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1676 (m : Model) : m.q 386 < 1 → m.v 42 ≤ m.v 386 → False := by
  intro h alt
  rw [perm460 m, perm468 m] at alt
  change m.x 0 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1679 (m : Model) : 1 < m.q 386 → m.v 62 ≤ m.v 44 → False := by
  intro h alt
  rw [perm086 m, perm084 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 8) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1684 (m : Model) : m.q 386 < 1 → m.v 42 ≤ m.v 62 → False := by
  intro h alt
  rw [perm064 m, perm068 m] at alt
  change m.x 0 * m.x 4 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1687 (m : Model) : 1 < m.q 386 → m.v 44 ≤ m.v 42 → False := by
  intro h alt
  rw [perm048 m, perm046 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1719 (m : Model) : 1 < m.q 395 → m.v 44 ≤ m.v 43 → False := by
  intro h alt
  rw [perm048 m, perm047 m] at alt
  change 1 < m.x 0 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1755 (m : Model) : ¬ 1 < m.q 467 → ¬ m.q 467 < 1 → ¬ m.q 467 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1759 (m : Model) : ¬ m.q 467 < 1 → ¬ 1 < m.q 1196 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 5 * m.x 6 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1760 (m : Model) : 1 < m.q 467 → ¬ 1 < m.q 1196 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (8 : Fin 9) ≤ 8))

theorem c1764 (m : Model) : m.q 467 < 1 → m.v 62 ≤ m.v 467 → False := by
  intro h alt
  rw [perm680 m, perm685 m] at alt
  change m.x 0 * m.x 5 * m.x 6 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 6) (m.hp 8) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
