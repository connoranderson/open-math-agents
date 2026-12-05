import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c3355 (m : Model) : 1 < m.q 1834 → m.v 376 ≤ m.v 203 → False := by
  intro h alt
  rw [perm457 m, perm452 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3359 (m : Model) : 1 < m.q 1834 → m.v 214 ≤ m.v 205 → False := by
  intro h alt
  rw [perm275 m, perm274 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3363 (m : Model) : 1 < m.q 1834 → m.v 214 ≤ m.v 203 → False := by
  intro h alt
  rw [perm257 m, perm254 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3367 (m : Model) : 1 < m.q 1834 → m.v 205 ≤ m.v 203 → False := by
  intro h alt
  rw [perm247 m, perm245 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3373 (m : Model) : 1 < m.q 1835 → m.q 1835 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3379 (m : Model) : 1 < m.q 1835 → m.v 377 ≤ m.v 215 → False := by
  intro h alt
  rw [perm584 m, perm582 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3383 (m : Model) : 1 < m.q 1835 → m.v 377 ≤ m.v 206 → False := by
  intro h alt
  rw [perm485 m, perm482 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3391 (m : Model) : 1 < m.q 1835 → m.v 215 ≤ m.v 206 → False := by
  intro h alt
  rw [perm285 m, perm284 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 8) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3395 (m : Model) : 1 < m.q 1835 → m.v 215 ≤ m.v 203 → False := by
  intro h alt
  rw [perm258 m, perm254 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3399 (m : Model) : 1 < m.q 1835 → m.v 206 ≤ m.v 203 → False := by
  intro h alt
  rw [perm248 m, perm245 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3405 (m : Model) : 1 < m.q 1843 → m.q 1843 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3410 (m : Model) : 1 < m.q 1843 → ¬ 1 < m.q 1924 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c3412 (m : Model) : 1 < m.q 1843 → ¬ 1 < m.q 1844 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c3413 (m : Model) : 1 < m.q 1843 → m.v 385 ≤ m.v 223 → False := by
  intro h alt
  rw [perm674 m, perm672 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3421 (m : Model) : 1 < m.q 1843 → m.v 385 ≤ m.v 204 → False := by
  intro h alt
  rw [perm467 m, perm462 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3425 (m : Model) : 1 < m.q 1843 → m.v 223 ≤ m.v 205 → False := by
  intro h alt
  rw [perm276 m, perm274 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3433 (m : Model) : 1 < m.q 1843 → m.v 205 ≤ m.v 204 → False := by
  intro h alt
  rw [perm247 m, perm246 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3439 (m : Model) : 1 < m.q 1844 → m.q 1844 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3446 (m : Model) : 1 < m.q 1844 → ¬ 1 < m.q 1853 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3459 (m : Model) : 1 < m.q 1844 → m.v 224 ≤ m.v 206 → False := by
  intro h alt
  rw [perm286 m, perm284 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 8) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3463 (m : Model) : 1 < m.q 1844 → m.v 224 ≤ m.v 204 → False := by
  intro h alt
  rw [perm268 m, perm264 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3467 (m : Model) : 1 < m.q 1844 → m.v 206 ≤ m.v 204 → False := by
  intro h alt
  rw [perm248 m, perm246 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3499 (m : Model) : 1 < m.q 1853 → m.v 206 ≤ m.v 205 → False := by
  intro h alt
  rw [perm248 m, perm247 m] at alt
  change 1 < m.x 2 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3505 (m : Model) : 1 < m.q 1924 → m.q 1924 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3510 (m : Model) : 1 < m.q 1924 → ¬ 1 < m.q 1925 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c3523 (m : Model) : 1 < m.q 1924 → m.v 223 ≤ m.v 214 → False := by
  intro h alt
  rw [perm276 m, perm275 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3527 (m : Model) : 1 < m.q 1924 → m.v 223 ≤ m.v 213 → False := by
  intro h alt
  rw [perm267 m, perm265 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3531 (m : Model) : 1 < m.q 1924 → m.v 214 ≤ m.v 213 → False := by
  intro h alt
  rw [perm257 m, perm256 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3537 (m : Model) : 1 < m.q 1925 → m.q 1925 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3542 (m : Model) : 1 < m.q 1925 → ¬ 1 < m.q 1934 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 5 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3555 (m : Model) : 1 < m.q 1925 → m.v 224 ≤ m.v 215 → False := by
  intro h alt
  rw [perm286 m, perm285 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 8) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3563 (m : Model) : 1 < m.q 1925 → m.v 215 ≤ m.v 213 → False := by
  intro h alt
  rw [perm258 m, perm256 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3595 (m : Model) : 1 < m.q 1934 → m.v 215 ≤ m.v 214 → False := by
  intro h alt
  rw [perm258 m, perm257 m] at alt
  change 1 < m.x 2 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 5) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3629 (m : Model) : ¬ 1 < m.q 2562 → ¬ m.q 2562 < 1 → ¬ m.q 2562 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3631 (m : Model) : 1 < m.q 2562 → m.q 2562 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3633 (m : Model) : ¬ m.q 2562 < 1 → ¬ 1 < m.q 2563 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 3 * m.x 4 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3635 (m : Model) : 1 < m.q 2562 → m.v 375 ≤ m.v 294 → False := by
  intro h alt
  rw [perm564 m, perm563 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3639 (m : Model) : 1 < m.q 2562 → m.v 375 ≤ m.v 285 → False := by
  intro h alt
  rw [perm465 m, perm463 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3643 (m : Model) : 1 < m.q 2562 → m.v 375 ≤ m.v 284 → False := by
  intro h alt
  rw [perm456 m, perm453 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3645 (m : Model) : m.q 2562 = 1 → ¬ m.v 284 ≤ m.v 375 → False := by
  intro h alt
  rw [perm453 m, perm456 m] at alt
  change m.x 3 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3647 (m : Model) : 1 < m.q 2562 → m.v 294 ≤ m.v 285 → False := by
  intro h alt
  rw [perm365 m, perm364 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3651 (m : Model) : 1 < m.q 2562 → m.v 294 ≤ m.v 284 → False := by
  intro h alt
  rw [perm356 m, perm354 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3655 (m : Model) : 1 < m.q 2562 → m.v 285 ≤ m.v 284 → False := by
  intro h alt
  rw [perm346 m, perm345 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3658 (m : Model) : m.q 2562 = 1 → ¬ m.v 285 ≤ m.v 284 → False := by
  intro h alt
  rw [perm346 m, perm345 m] at alt
  change m.x 3 * m.x 4 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3661 (m : Model) : 1 < m.q 2563 → m.q 2563 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3664 (m : Model) : 1 < m.q 2563 → ¬ 1 < m.q 2572 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c3666 (m : Model) : 1 < m.q 2563 → ¬ 1 < m.q 2564 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c3667 (m : Model) : 1 < m.q 2563 → m.v 376 ≤ m.v 295 → False := by
  intro h alt
  rw [perm574 m, perm573 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3671 (m : Model) : 1 < m.q 2563 → m.v 376 ≤ m.v 286 → False := by
  intro h alt
  rw [perm475 m, perm473 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3675 (m : Model) : 1 < m.q 2563 → m.v 376 ≤ m.v 284 → False := by
  intro h alt
  rw [perm457 m, perm453 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3679 (m : Model) : 1 < m.q 2563 → m.v 295 ≤ m.v 286 → False := by
  intro h alt
  rw [perm375 m, perm374 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3683 (m : Model) : 1 < m.q 2563 → m.v 295 ≤ m.v 284 → False := by
  intro h alt
  rw [perm357 m, perm354 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3687 (m : Model) : 1 < m.q 2563 → m.v 286 ≤ m.v 284 → False := by
  intro h alt
  rw [perm347 m, perm345 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3693 (m : Model) : 1 < m.q 2564 → m.q 2564 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3697 (m : Model) : 1 < m.q 2564 → m.v 377 ≤ m.v 296 → False := by
  intro h alt
  rw [perm584 m, perm583 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3701 (m : Model) : 1 < m.q 2564 → m.v 377 ≤ m.v 287 → False := by
  intro h alt
  rw [perm485 m, perm483 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3705 (m : Model) : 1 < m.q 2564 → m.v 377 ≤ m.v 284 → False := by
  intro h alt
  rw [perm458 m, perm453 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3709 (m : Model) : 1 < m.q 2564 → m.v 296 ≤ m.v 287 → False := by
  intro h alt
  rw [perm385 m, perm384 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3713 (m : Model) : 1 < m.q 2564 → m.v 296 ≤ m.v 284 → False := by
  intro h alt
  rw [perm358 m, perm354 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3717 (m : Model) : 1 < m.q 2564 → m.v 287 ≤ m.v 284 → False := by
  intro h alt
  rw [perm348 m, perm345 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3723 (m : Model) : 1 < m.q 2572 → m.q 2572 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3726 (m : Model) : 1 < m.q 2572 → ¬ 1 < m.q 2653 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c3728 (m : Model) : 1 < m.q 2572 → ¬ 1 < m.q 2573 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c3729 (m : Model) : 1 < m.q 2572 → m.v 385 ≤ m.v 304 → False := by
  intro h alt
  rw [perm674 m, perm673 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3733 (m : Model) : 1 < m.q 2572 → m.v 385 ≤ m.v 286 → False := by
  intro h alt
  rw [perm476 m, perm473 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3741 (m : Model) : 1 < m.q 2572 → m.v 304 ≤ m.v 286 → False := by
  intro h alt
  rw [perm376 m, perm374 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3749 (m : Model) : 1 < m.q 2572 → m.v 286 ≤ m.v 285 → False := by
  intro h alt
  rw [perm347 m, perm346 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3755 (m : Model) : 1 < m.q 2573 → m.q 2573 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3760 (m : Model) : 1 < m.q 2573 → ¬ 1 < m.q 2582 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 4 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3761 (m : Model) : 1 < m.q 2573 → m.v 386 ≤ m.v 305 → False := by
  intro h alt
  rw [perm684 m, perm683 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.Nine
