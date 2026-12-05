import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c3765 (m : Model) : 1 < m.q 2573 → m.v 386 ≤ m.v 287 → False := by
  intro h alt
  rw [perm486 m, perm483 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3773 (m : Model) : 1 < m.q 2573 → m.v 305 ≤ m.v 287 → False := by
  intro h alt
  rw [perm386 m, perm384 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3781 (m : Model) : 1 < m.q 2573 → m.v 287 ≤ m.v 285 → False := by
  intro h alt
  rw [perm348 m, perm346 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3787 (m : Model) : 1 < m.q 2582 → m.q 2582 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3791 (m : Model) : 1 < m.q 2582 → m.v 395 ≤ m.v 314 → False := by
  intro h alt
  rw [perm784 m, perm783 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 7) (m.hp 8) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3799 (m : Model) : 1 < m.q 2582 → m.v 395 ≤ m.v 286 → False := by
  intro h alt
  rw [perm478 m, perm473 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3807 (m : Model) : 1 < m.q 2582 → m.v 314 ≤ m.v 286 → False := by
  intro h alt
  rw [perm378 m, perm374 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3811 (m : Model) : 1 < m.q 2582 → m.v 287 ≤ m.v 286 → False := by
  intro h alt
  rw [perm348 m, perm347 m] at alt
  change 1 < m.x 3 * m.x 4 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3817 (m : Model) : 1 < m.q 2653 → m.q 2653 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3820 (m : Model) : 1 < m.q 2653 → ¬ 1 < m.q 3382 → False := by
  intro h n
  change ¬ 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7))

theorem c3822 (m : Model) : 1 < m.q 2653 → ¬ 1 < m.q 2654 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c3827 (m : Model) : 1 < m.q 2653 → m.v 466 ≤ m.v 295 → False := by
  intro h alt
  rw [perm576 m, perm573 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3831 (m : Model) : 1 < m.q 2653 → m.v 466 ≤ m.v 294 → False := by
  intro h alt
  rw [perm567 m, perm563 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3835 (m : Model) : 1 < m.q 2653 → m.v 304 ≤ m.v 295 → False := by
  intro h alt
  rw [perm376 m, perm375 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3839 (m : Model) : 1 < m.q 2653 → m.v 304 ≤ m.v 294 → False := by
  intro h alt
  rw [perm367 m, perm365 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3843 (m : Model) : 1 < m.q 2653 → m.v 295 ≤ m.v 294 → False := by
  intro h alt
  rw [perm357 m, perm356 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3849 (m : Model) : 1 < m.q 2654 → m.q 2654 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3854 (m : Model) : 1 < m.q 2654 → ¬ 1 < m.q 2663 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 5 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3855 (m : Model) : 1 < m.q 2654 → m.v 467 ≤ m.v 305 → False := by
  intro h alt
  rw [perm685 m, perm683 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3859 (m : Model) : 1 < m.q 2654 → m.v 467 ≤ m.v 296 → False := by
  intro h alt
  rw [perm586 m, perm583 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3863 (m : Model) : 1 < m.q 2654 → m.v 467 ≤ m.v 294 → False := by
  intro h alt
  rw [perm568 m, perm563 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3867 (m : Model) : 1 < m.q 2654 → m.v 305 ≤ m.v 296 → False := by
  intro h alt
  rw [perm386 m, perm385 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3871 (m : Model) : 1 < m.q 2654 → m.v 305 ≤ m.v 294 → False := by
  intro h alt
  rw [perm368 m, perm365 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3875 (m : Model) : 1 < m.q 2654 → m.v 296 ≤ m.v 294 → False := by
  intro h alt
  rw [perm358 m, perm356 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3881 (m : Model) : 1 < m.q 2663 → m.q 2663 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3886 (m : Model) : 1 < m.q 2663 → ¬ 1 < m.q 2744 → False := by
  intro h n
  change ¬ 1 < m.x 3 * m.x 6 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3895 (m : Model) : 1 < m.q 2663 → m.v 476 ≤ m.v 295 → False := by
  intro h alt
  rw [perm578 m, perm573 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3899 (m : Model) : 1 < m.q 2663 → m.v 314 ≤ m.v 296 → False := by
  intro h alt
  rw [perm387 m, perm385 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3903 (m : Model) : 1 < m.q 2663 → m.v 314 ≤ m.v 295 → False := by
  intro h alt
  rw [perm378 m, perm375 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3907 (m : Model) : 1 < m.q 2663 → m.v 296 ≤ m.v 295 → False := by
  intro h alt
  rw [perm358 m, perm357 m] at alt
  change 1 < m.x 3 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3913 (m : Model) : 1 < m.q 2744 → m.q 2744 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3929 (m : Model) : 1 < m.q 2744 → m.v 314 ≤ m.v 305 → False := by
  intro h alt
  rw [perm387 m, perm386 m] at alt
  change 1 < m.x 3 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3937 (m : Model) : 1 < m.q 2744 → m.v 305 ≤ m.v 304 → False := by
  intro h alt
  rw [perm368 m, perm367 m] at alt
  change 1 < m.x 3 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3943 (m : Model) : 1 < m.q 3382 → m.q 3382 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3946 (m : Model) : 1 < m.q 3382 → ¬ 1 < m.q 3383 → False := by
  intro h n
  change ¬ 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 8))

theorem c3947 (m : Model) : 1 < m.q 3382 → m.v 466 ≤ m.v 385 → False := by
  intro h alt
  rw [perm675 m, perm674 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 7) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3951 (m : Model) : 1 < m.q 3382 → m.v 466 ≤ m.v 376 → False := by
  intro h alt
  rw [perm576 m, perm574 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3955 (m : Model) : 1 < m.q 3382 → m.v 466 ≤ m.v 375 → False := by
  intro h alt
  rw [perm567 m, perm564 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3959 (m : Model) : 1 < m.q 3382 → m.v 385 ≤ m.v 376 → False := by
  intro h alt
  rw [perm476 m, perm475 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3963 (m : Model) : 1 < m.q 3382 → m.v 385 ≤ m.v 375 → False := by
  intro h alt
  rw [perm467 m, perm465 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3967 (m : Model) : 1 < m.q 3382 → m.v 376 ≤ m.v 375 → False := by
  intro h alt
  rw [perm457 m, perm456 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3973 (m : Model) : 1 < m.q 3383 → m.q 3383 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3976 (m : Model) : 1 < m.q 3383 → ¬ 1 < m.q 3392 → False := by
  intro h n
  change ¬ 1 < m.x 4 * m.x 5 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c3977 (m : Model) : 1 < m.q 3383 → m.v 467 ≤ m.v 386 → False := by
  intro h alt
  rw [perm685 m, perm684 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3981 (m : Model) : 1 < m.q 3383 → m.v 467 ≤ m.v 377 → False := by
  intro h alt
  rw [perm586 m, perm584 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3985 (m : Model) : 1 < m.q 3383 → m.v 467 ≤ m.v 375 → False := by
  intro h alt
  rw [perm568 m, perm564 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3989 (m : Model) : 1 < m.q 3383 → m.v 386 ≤ m.v 377 → False := by
  intro h alt
  rw [perm486 m, perm485 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3993 (m : Model) : 1 < m.q 3383 → m.v 386 ≤ m.v 375 → False := by
  intro h alt
  rw [perm468 m, perm465 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3997 (m : Model) : 1 < m.q 3383 → m.v 377 ≤ m.v 375 → False := by
  intro h alt
  rw [perm458 m, perm456 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4003 (m : Model) : 1 < m.q 3392 → m.q 3392 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c4006 (m : Model) : 1 < m.q 3392 → ¬ 1 < m.q 3473 → False := by
  intro h n
  change ¬ 1 < m.x 4 * m.x 6 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (4 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c4007 (m : Model) : 1 < m.q 3392 → m.v 476 ≤ m.v 395 → False := by
  intro h alt
  rw [perm785 m, perm784 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 7) (m.hp 8) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4015 (m : Model) : 1 < m.q 3392 → m.v 476 ≤ m.v 376 → False := by
  intro h alt
  rw [perm578 m, perm574 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 7) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4019 (m : Model) : 1 < m.q 3392 → m.v 395 ≤ m.v 377 → False := by
  intro h alt
  rw [perm487 m, perm485 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4023 (m : Model) : 1 < m.q 3392 → m.v 395 ≤ m.v 376 → False := by
  intro h alt
  rw [perm478 m, perm475 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 8) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4027 (m : Model) : 1 < m.q 3392 → m.v 377 ≤ m.v 376 → False := by
  intro h alt
  rw [perm458 m, perm457 m] at alt
  change 1 < m.x 4 * m.x 5 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4033 (m : Model) : 1 < m.q 3473 → m.q 3473 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c4036 (m : Model) : 1 < m.q 3473 → ¬ 1 < m.q 4202 → False := by
  intro h n
  change ¬ 1 < m.x 5 * m.x 6 * m.x 7 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6) (by decide : (7 : Fin 9) ≤ 7) (by decide : (8 : Fin 9) ≤ 8))

theorem c4037 (m : Model) : 1 < m.q 3473 → m.v 557 ≤ m.v 395 → False := by
  intro h alt
  rw [perm786 m, perm784 m] at alt
  change 1 < m.x 4 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 7) (m.hp 8) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4041 (m : Model) : 1 < m.q 3473 → m.v 557 ≤ m.v 386 → False := by
  intro h alt
  rw [perm687 m, perm684 m] at alt
  change 1 < m.x 4 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4049 (m : Model) : 1 < m.q 3473 → m.v 395 ≤ m.v 386 → False := by
  intro h alt
  rw [perm487 m, perm486 m] at alt
  change 1 < m.x 4 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4057 (m : Model) : 1 < m.q 3473 → m.v 386 ≤ m.v 385 → False := by
  intro h alt
  rw [perm468 m, perm467 m] at alt
  change 1 < m.x 4 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4063 (m : Model) : 1 < m.q 4202 → m.q 4202 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c4069 (m : Model) : 1 < m.q 4202 → m.v 557 ≤ m.v 467 → False := by
  intro h alt
  rw [perm687 m, perm685 m] at alt
  change 1 < m.x 5 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 6) (m.hp 8) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4077 (m : Model) : 1 < m.q 4202 → m.v 476 ≤ m.v 467 → False := by
  intro h alt
  rw [perm587 m, perm586 m] at alt
  change 1 < m.x 5 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 8) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4085 (m : Model) : 1 < m.q 4202 → m.v 467 ≤ m.v 466 → False := by
  intro h alt
  rw [perm568 m, perm567 m] at alt
  change 1 < m.x 5 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c4099 (m : Model) : m.q 2562 < 1 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inr h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4118 (m : Model) : 1 < m.q 103 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 1, 2, 4, 5, 6, 7]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4126 (m : Model) : 1 < m.q 104 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 1, 2, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4136 (m : Model) : 1 < m.q 113 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 1, 3, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩


end RectangularCircumradii.Signed.Nine
