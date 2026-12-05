import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2977 (m : Model) : 1 < m.q 1286 → m.v 152 ≤ m.v 143 → False := by
  intro h alt
  rw [perm187 m, perm186 m] at alt
  change 1 < m.x 1 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 8) (m.hp 7) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2981 (m : Model) : 1 < m.q 1286 → m.v 152 ≤ m.v 142 → False := by
  intro h alt
  rw [perm178 m, perm176 m] at alt
  change 1 < m.x 1 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 7) (m.hp 8) (m.hp 6) (m.ord (by decide : (6 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2985 (m : Model) : 1 < m.q 1286 → m.v 143 ≤ m.v 142 → False := by
  intro h alt
  rw [perm168 m, perm167 m] at alt
  change 1 < m.x 1 * m.x 6 * m.x 7 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 6) (m.hp 8) (m.hp 7) (m.ord (by decide : (7 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2989 (m : Model) : ¬ 1 < m.q 1742 → ¬ m.q 1742 < 1 → ¬ m.q 1742 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c2992 (m : Model) : m.q 1742 < 1 → m.q 1742 = 1 → False := by
  intro h g
  exact h.ne g

theorem c2993 (m : Model) : ¬ m.q 1742 < 1 → ¬ 1 < m.q 1743 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c2996 (m : Model) : m.q 1742 < 1 → m.v 203 ≤ m.v 284 → False := by
  intro h alt
  rw [perm452 m, perm453 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c2997 (m : Model) : m.q 1742 = 1 → ¬ m.v 203 ≤ m.v 284 → False := by
  intro h alt
  rw [perm452 m, perm453 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3000 (m : Model) : m.q 1742 < 1 → m.v 194 ≤ m.v 284 → False := by
  intro h alt
  rw [perm352 m, perm354 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3004 (m : Model) : m.q 1742 < 1 → m.v 193 ≤ m.v 284 → False := by
  intro h alt
  rw [perm342 m, perm345 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3005 (m : Model) : m.q 1742 = 1 → ¬ m.v 193 ≤ m.v 284 → False := by
  intro h alt
  rw [perm342 m, perm345 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3008 (m : Model) : m.q 1742 < 1 → m.v 194 ≤ m.v 203 → False := by
  intro h alt
  rw [perm253 m, perm254 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3012 (m : Model) : m.q 1742 < 1 → m.v 193 ≤ m.v 203 → False := by
  intro h alt
  rw [perm243 m, perm245 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3013 (m : Model) : m.q 1742 = 1 → ¬ m.v 193 ≤ m.v 203 → False := by
  intro h alt
  rw [perm243 m, perm245 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3016 (m : Model) : m.q 1742 < 1 → m.v 193 ≤ m.v 194 → False := by
  intro h alt
  rw [perm234 m, perm235 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3017 (m : Model) : m.q 1742 = 1 → ¬ m.v 193 ≤ m.v 194 → False := by
  intro h alt
  rw [perm234 m, perm235 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3019 (m : Model) : ¬ 1 < m.q 1743 → ¬ m.q 1743 < 1 → ¬ m.q 1743 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3021 (m : Model) : 1 < m.q 1743 → m.q 1743 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3022 (m : Model) : m.q 1743 < 1 → m.q 1743 = 1 → False := by
  intro h g
  exact h.ne g

theorem c3023 (m : Model) : ¬ m.q 1743 < 1 → ¬ 1 < m.q 1752 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3024 (m : Model) : 1 < m.q 1743 → ¬ 1 < m.q 1752 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c3025 (m : Model) : ¬ m.q 1743 < 1 → ¬ 1 < m.q 1744 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3027 (m : Model) : 1 < m.q 1743 → m.v 285 ≤ m.v 204 → False := by
  intro h alt
  rw [perm463 m, perm462 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3028 (m : Model) : m.q 1743 < 1 → m.v 204 ≤ m.v 285 → False := by
  intro h alt
  rw [perm462 m, perm463 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3030 (m : Model) : m.q 1743 = 1 → ¬ m.v 285 ≤ m.v 204 → False := by
  intro h alt
  rw [perm463 m, perm462 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3031 (m : Model) : 1 < m.q 1743 → m.v 285 ≤ m.v 195 → False := by
  intro h alt
  rw [perm364 m, perm362 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3032 (m : Model) : m.q 1743 < 1 → m.v 195 ≤ m.v 285 → False := by
  intro h alt
  rw [perm362 m, perm364 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3033 (m : Model) : m.q 1743 = 1 → ¬ m.v 195 ≤ m.v 285 → False := by
  intro h alt
  rw [perm362 m, perm364 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3034 (m : Model) : m.q 1743 = 1 → ¬ m.v 285 ≤ m.v 195 → False := by
  intro h alt
  rw [perm364 m, perm362 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3035 (m : Model) : 1 < m.q 1743 → m.v 285 ≤ m.v 193 → False := by
  intro h alt
  rw [perm346 m, perm342 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3036 (m : Model) : m.q 1743 < 1 → m.v 193 ≤ m.v 285 → False := by
  intro h alt
  rw [perm342 m, perm346 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3037 (m : Model) : m.q 1743 = 1 → ¬ m.v 193 ≤ m.v 285 → False := by
  intro h alt
  rw [perm342 m, perm346 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3039 (m : Model) : 1 < m.q 1743 → m.v 204 ≤ m.v 195 → False := by
  intro h alt
  rw [perm264 m, perm263 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3040 (m : Model) : m.q 1743 < 1 → m.v 195 ≤ m.v 204 → False := by
  intro h alt
  rw [perm263 m, perm264 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3043 (m : Model) : 1 < m.q 1743 → m.v 204 ≤ m.v 193 → False := by
  intro h alt
  rw [perm246 m, perm243 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3044 (m : Model) : m.q 1743 < 1 → m.v 193 ≤ m.v 204 → False := by
  intro h alt
  rw [perm243 m, perm246 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3045 (m : Model) : m.q 1743 = 1 → ¬ m.v 193 ≤ m.v 204 → False := by
  intro h alt
  rw [perm243 m, perm246 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3047 (m : Model) : 1 < m.q 1743 → m.v 195 ≤ m.v 193 → False := by
  intro h alt
  rw [perm236 m, perm234 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3048 (m : Model) : m.q 1743 < 1 → m.v 193 ≤ m.v 195 → False := by
  intro h alt
  rw [perm234 m, perm236 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3050 (m : Model) : m.q 1743 = 1 → ¬ m.v 195 ≤ m.v 193 → False := by
  intro h alt
  rw [perm236 m, perm234 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3051 (m : Model) : ¬ 1 < m.q 1744 → ¬ m.q 1744 < 1 → ¬ m.q 1744 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3053 (m : Model) : 1 < m.q 1744 → m.q 1744 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3057 (m : Model) : ¬ m.q 1744 < 1 → ¬ 1 < m.q 1745 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3058 (m : Model) : 1 < m.q 1744 → ¬ 1 < m.q 1745 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (7 : Fin 9) ≤ 8))

theorem c3059 (m : Model) : 1 < m.q 1744 → m.v 286 ≤ m.v 205 → False := by
  intro h alt
  rw [perm473 m, perm472 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3063 (m : Model) : 1 < m.q 1744 → m.v 286 ≤ m.v 196 → False := by
  intro h alt
  rw [perm374 m, perm372 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3071 (m : Model) : 1 < m.q 1744 → m.v 205 ≤ m.v 196 → False := by
  intro h alt
  rw [perm274 m, perm273 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3073 (m : Model) : m.q 1744 = 1 → ¬ m.v 196 ≤ m.v 205 → False := by
  intro h alt
  rw [perm273 m, perm274 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3077 (m : Model) : m.q 1744 = 1 → ¬ m.v 193 ≤ m.v 205 → False := by
  intro h alt
  rw [perm243 m, perm247 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3079 (m : Model) : 1 < m.q 1744 → m.v 196 ≤ m.v 193 → False := by
  intro h alt
  rw [perm237 m, perm234 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3080 (m : Model) : m.q 1744 < 1 → m.v 193 ≤ m.v 196 → False := by
  intro h alt
  rw [perm234 m, perm237 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3083 (m : Model) : ¬ 1 < m.q 1745 → ¬ m.q 1745 < 1 → ¬ m.q 1745 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3085 (m : Model) : 1 < m.q 1745 → m.q 1745 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c3088 (m : Model) : 1 < m.q 1745 → ¬ 1 < m.q 1754 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 5) (by decide : (8 : Fin 9) ≤ 8))

theorem c3089 (m : Model) : 1 < m.q 1745 → m.v 287 ≤ m.v 206 → False := by
  intro h alt
  rw [perm483 m, perm482 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 8) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3093 (m : Model) : 1 < m.q 1745 → m.v 287 ≤ m.v 197 → False := by
  intro h alt
  rw [perm384 m, perm382 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3095 (m : Model) : m.q 1745 = 1 → ¬ m.v 197 ≤ m.v 287 → False := by
  intro h alt
  rw [perm382 m, perm384 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 8) (m.hp 2) (m.hp 4) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c3097 (m : Model) : 1 < m.q 1745 → m.v 287 ≤ m.v 193 → False := by
  intro h alt
  rw [perm348 m, perm342 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3101 (m : Model) : 1 < m.q 1745 → m.v 206 ≤ m.v 197 → False := by
  intro h alt
  rw [perm284 m, perm283 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 8) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3105 (m : Model) : 1 < m.q 1745 → m.v 206 ≤ m.v 193 → False := by
  intro h alt
  rw [perm248 m, perm243 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 4) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3106 (m : Model) : m.q 1745 < 1 → m.v 193 ≤ m.v 206 → False := by
  intro h alt
  rw [perm243 m, perm248 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3108 (m : Model) : m.q 1745 = 1 → ¬ m.v 206 ≤ m.v 193 → False := by
  intro h alt
  rw [perm248 m, perm243 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3109 (m : Model) : 1 < m.q 1745 → m.v 197 ≤ m.v 193 → False := by
  intro h alt
  rw [perm238 m, perm234 m] at alt
  change 1 < m.x 2 * m.x 3 * m.x 4 * m.x 8 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3110 (m : Model) : m.q 1745 < 1 → m.v 193 ≤ m.v 197 → False := by
  intro h alt
  rw [perm234 m, perm238 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c3112 (m : Model) : m.q 1745 = 1 → ¬ m.v 197 ≤ m.v 193 → False := by
  intro h alt
  rw [perm238 m, perm234 m] at alt
  change m.x 2 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.le

theorem c3113 (m : Model) : ¬ 1 < m.q 1752 → ¬ m.q 1752 < 1 → ¬ m.q 1752 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c3116 (m : Model) : m.q 1752 < 1 → m.q 1752 = 1 → False := by
  intro h g
  exact h.ne g

theorem c3118 (m : Model) : 1 < m.q 1752 → ¬ 1 < m.q 1833 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c3119 (m : Model) : ¬ m.q 1752 < 1 → ¬ 1 < m.q 1753 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 2 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c3120 (m : Model) : 1 < m.q 1752 → ¬ 1 < m.q 1753 → False := by
  intro h n
  change ¬ 1 < m.x 2 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7))


end RectangularCircumradii.Signed.Nine
