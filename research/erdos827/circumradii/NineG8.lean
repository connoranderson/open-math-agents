import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2371 (m : Model) : 1 < m.q 1014 → m.v 285 ≤ m.v 123 → False := by
  intro h alt
  rw [perm463 m, perm461 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2372 (m : Model) : m.q 1014 < 1 → m.v 123 ≤ m.v 285 → False := by
  intro h alt
  rw [perm461 m, perm463 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2373 (m : Model) : m.q 1014 = 1 → ¬ m.v 123 ≤ m.v 285 → False := by
  intro h alt
  rw [perm461 m, perm463 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2374 (m : Model) : m.q 1014 = 1 → ¬ m.v 285 ≤ m.v 123 → False := by
  intro h alt
  rw [perm463 m, perm461 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2375 (m : Model) : 1 < m.q 1014 → m.v 285 ≤ m.v 114 → False := by
  intro h alt
  rw [perm364 m, perm361 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2376 (m : Model) : m.q 1014 < 1 → m.v 114 ≤ m.v 285 → False := by
  intro h alt
  rw [perm361 m, perm364 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2377 (m : Model) : m.q 1014 = 1 → ¬ m.v 114 ≤ m.v 285 → False := by
  intro h alt
  rw [perm361 m, perm364 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2379 (m : Model) : 1 < m.q 1014 → m.v 285 ≤ m.v 112 → False := by
  intro h alt
  rw [perm346 m, perm341 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2380 (m : Model) : m.q 1014 < 1 → m.v 112 ≤ m.v 285 → False := by
  intro h alt
  rw [perm341 m, perm346 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2381 (m : Model) : m.q 1014 = 1 → ¬ m.v 112 ≤ m.v 285 → False := by
  intro h alt
  rw [perm341 m, perm346 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2383 (m : Model) : 1 < m.q 1014 → m.v 123 ≤ m.v 114 → False := by
  intro h alt
  rw [perm164 m, perm163 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2384 (m : Model) : m.q 1014 < 1 → m.v 114 ≤ m.v 123 → False := by
  intro h alt
  rw [perm163 m, perm164 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2387 (m : Model) : 1 < m.q 1014 → m.v 123 ≤ m.v 112 → False := by
  intro h alt
  rw [perm146 m, perm143 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2388 (m : Model) : m.q 1014 < 1 → m.v 112 ≤ m.v 123 → False := by
  intro h alt
  rw [perm143 m, perm146 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2389 (m : Model) : m.q 1014 = 1 → ¬ m.v 112 ≤ m.v 123 → False := by
  intro h alt
  rw [perm143 m, perm146 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2391 (m : Model) : 1 < m.q 1014 → m.v 114 ≤ m.v 112 → False := by
  intro h alt
  rw [perm136 m, perm134 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2392 (m : Model) : m.q 1014 < 1 → m.v 112 ≤ m.v 114 → False := by
  intro h alt
  rw [perm134 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2393 (m : Model) : m.q 1014 = 1 → ¬ m.v 112 ≤ m.v 114 → False := by
  intro h alt
  rw [perm134 m, perm136 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2397 (m : Model) : 1 < m.q 1015 → m.q 1015 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2403 (m : Model) : ¬ m.q 1015 < 1 → ¬ 1 < m.q 1016 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2404 (m : Model) : 1 < m.q 1015 → ¬ 1 < m.q 1016 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (7 : Fin 9) ≤ 8))

theorem c2405 (m : Model) : 1 < m.q 1015 → m.v 286 ≤ m.v 124 → False := by
  intro h alt
  rw [perm473 m, perm471 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2407 (m : Model) : m.q 1015 = 1 → ¬ m.v 124 ≤ m.v 286 → False := by
  intro h alt
  rw [perm471 m, perm473 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2409 (m : Model) : 1 < m.q 1015 → m.v 286 ≤ m.v 115 → False := by
  intro h alt
  rw [perm374 m, perm371 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2413 (m : Model) : 1 < m.q 1015 → m.v 286 ≤ m.v 112 → False := by
  intro h alt
  rw [perm347 m, perm341 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2414 (m : Model) : m.q 1015 < 1 → m.v 112 ≤ m.v 286 → False := by
  intro h alt
  rw [perm341 m, perm347 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2418 (m : Model) : m.q 1015 < 1 → m.v 115 ≤ m.v 124 → False := by
  intro h alt
  rw [perm173 m, perm174 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2421 (m : Model) : 1 < m.q 1015 → m.v 124 ≤ m.v 112 → False := by
  intro h alt
  rw [perm147 m, perm143 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2422 (m : Model) : m.q 1015 < 1 → m.v 112 ≤ m.v 124 → False := by
  intro h alt
  rw [perm143 m, perm147 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2425 (m : Model) : 1 < m.q 1015 → m.v 115 ≤ m.v 112 → False := by
  intro h alt
  rw [perm137 m, perm134 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2426 (m : Model) : m.q 1015 < 1 → m.v 112 ≤ m.v 115 → False := by
  intro h alt
  rw [perm134 m, perm137 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2429 (m : Model) : ¬ 1 < m.q 1016 → ¬ m.q 1016 < 1 → ¬ m.q 1016 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2431 (m : Model) : 1 < m.q 1016 → m.q 1016 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2432 (m : Model) : m.q 1016 < 1 → m.q 1016 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2433 (m : Model) : ¬ m.q 1016 < 1 → ¬ 1 < m.q 1745 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2435 (m : Model) : ¬ m.q 1016 < 1 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2436 (m : Model) : 1 < m.q 1016 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 5) (by decide : (8 : Fin 9) ≤ 8))

theorem c2437 (m : Model) : 1 < m.q 1016 → m.v 287 ≤ m.v 125 → False := by
  intro h alt
  rw [perm483 m, perm481 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2438 (m : Model) : m.q 1016 < 1 → m.v 125 ≤ m.v 287 → False := by
  intro h alt
  rw [perm481 m, perm483 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2439 (m : Model) : m.q 1016 = 1 → ¬ m.v 125 ≤ m.v 287 → False := by
  intro h alt
  rw [perm481 m, perm483 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 8) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2440 (m : Model) : m.q 1016 = 1 → ¬ m.v 287 ≤ m.v 125 → False := by
  intro h alt
  rw [perm483 m, perm481 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 8) (m.hp 1) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2441 (m : Model) : 1 < m.q 1016 → m.v 287 ≤ m.v 116 → False := by
  intro h alt
  rw [perm384 m, perm381 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2442 (m : Model) : m.q 1016 < 1 → m.v 116 ≤ m.v 287 → False := by
  intro h alt
  rw [perm381 m, perm384 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2443 (m : Model) : m.q 1016 = 1 → ¬ m.v 116 ≤ m.v 287 → False := by
  intro h alt
  rw [perm381 m, perm384 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 8) (m.hp 1) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2445 (m : Model) : 1 < m.q 1016 → m.v 287 ≤ m.v 112 → False := by
  intro h alt
  rw [perm348 m, perm341 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2448 (m : Model) : m.q 1016 = 1 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro h alt
  rw [perm348 m, perm341 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2450 (m : Model) : m.q 1016 < 1 → m.v 116 ≤ m.v 125 → False := by
  intro h alt
  rw [perm183 m, perm184 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 8) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2453 (m : Model) : 1 < m.q 1016 → m.v 125 ≤ m.v 112 → False := by
  intro h alt
  rw [perm148 m, perm143 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2454 (m : Model) : m.q 1016 < 1 → m.v 112 ≤ m.v 125 → False := by
  intro h alt
  rw [perm143 m, perm148 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2456 (m : Model) : m.q 1016 = 1 → ¬ m.v 125 ≤ m.v 112 → False := by
  intro h alt
  rw [perm148 m, perm143 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c2457 (m : Model) : 1 < m.q 1016 → m.v 116 ≤ m.v 112 → False := by
  intro h alt
  rw [perm138 m, perm134 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2458 (m : Model) : m.q 1016 < 1 → m.v 112 ≤ m.v 116 → False := by
  intro h alt
  rw [perm134 m, perm138 m] at alt
  change m.x 1 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2461 (m : Model) : ¬ 1 < m.q 1023 → ¬ m.q 1023 < 1 → ¬ m.q 1023 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2463 (m : Model) : 1 < m.q 1023 → m.q 1023 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c2464 (m : Model) : m.q 1023 < 1 → m.q 1023 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2465 (m : Model) : ¬ m.q 1023 < 1 → ¬ 1 < m.q 1752 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2466 (m : Model) : 1 < m.q 1023 → ¬ 1 < m.q 1752 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c2467 (m : Model) : ¬ m.q 1023 < 1 → ¬ 1 < m.q 1104 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2468 (m : Model) : 1 < m.q 1023 → ¬ 1 < m.q 1104 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c2469 (m : Model) : ¬ m.q 1023 < 1 → ¬ 1 < m.q 1024 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2470 (m : Model) : 1 < m.q 1023 → ¬ 1 < m.q 1024 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (1 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7))

theorem c2471 (m : Model) : 1 < m.q 1023 → m.v 294 ≤ m.v 132 → False := by
  intro h alt
  rw [perm563 m, perm561 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2472 (m : Model) : m.q 1023 < 1 → m.v 132 ≤ m.v 294 → False := by
  intro h alt
  rw [perm561 m, perm563 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2475 (m : Model) : 1 < m.q 1023 → m.v 294 ≤ m.v 114 → False := by
  intro h alt
  rw [perm365 m, perm361 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2476 (m : Model) : m.q 1023 < 1 → m.v 114 ≤ m.v 294 → False := by
  intro h alt
  rw [perm361 m, perm365 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2479 (m : Model) : 1 < m.q 1023 → m.v 294 ≤ m.v 113 → False := by
  intro h alt
  rw [perm356 m, perm351 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2480 (m : Model) : m.q 1023 < 1 → m.v 113 ≤ m.v 294 → False := by
  intro h alt
  rw [perm351 m, perm356 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2481 (m : Model) : m.q 1023 = 1 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro h alt
  rw [perm351 m, perm356 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c2483 (m : Model) : 1 < m.q 1023 → m.v 132 ≤ m.v 114 → False := by
  intro h alt
  rw [perm165 m, perm163 m] at alt
  change 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2484 (m : Model) : m.q 1023 < 1 → m.v 114 ≤ m.v 132 → False := by
  intro h alt
  rw [perm163 m, perm165 m] at alt
  change m.x 1 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
