import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c696 (m : Model) : m.q 193 < 1 → m.v 21 ≤ m.v 193 → False := by
  intro h alt
  rw [perm230 m, perm234 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c700 (m : Model) : m.q 193 < 1 → m.v 22 ≤ m.v 31 → False := by
  intro h alt
  rw [perm042 m, perm043 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c704 (m : Model) : m.q 193 < 1 → m.v 21 ≤ m.v 31 → False := by
  intro h alt
  rw [perm032 m, perm034 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c708 (m : Model) : m.q 193 < 1 → m.v 21 ≤ m.v 22 → False := by
  intro h alt
  rw [perm023 m, perm024 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c714 (m : Model) : m.q 194 < 1 → m.q 194 = 1 → False := by
  intro h g
  exact h.ne g

theorem c717 (m : Model) : ¬ m.q 194 < 1 → ¬ 1 < m.q 203 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c722 (m : Model) : m.q 194 < 1 → m.v 32 ≤ m.v 194 → False := by
  intro h alt
  rw [perm350 m, perm352 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c726 (m : Model) : m.q 194 < 1 → m.v 23 ≤ m.v 194 → False := by
  intro h alt
  rw [perm250 m, perm253 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c730 (m : Model) : m.q 194 < 1 → m.v 21 ≤ m.v 194 → False := by
  intro h alt
  rw [perm230 m, perm235 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c734 (m : Model) : m.q 194 < 1 → m.v 23 ≤ m.v 32 → False := by
  intro h alt
  rw [perm052 m, perm053 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c738 (m : Model) : m.q 194 < 1 → m.v 21 ≤ m.v 32 → False := by
  intro h alt
  rw [perm032 m, perm035 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c742 (m : Model) : m.q 194 < 1 → m.v 21 ≤ m.v 23 → False := by
  intro h alt
  rw [perm023 m, perm025 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c745 (m : Model) : ¬ 1 < m.q 195 → ¬ m.q 195 < 1 → ¬ m.q 195 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c748 (m : Model) : m.q 195 < 1 → m.q 195 = 1 → False := by
  intro h g
  exact h.ne g

theorem c749 (m : Model) : ¬ m.q 195 < 1 → ¬ 1 < m.q 924 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c750 (m : Model) : 1 < m.q 195 → ¬ 1 < m.q 924 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (6 : Fin 9) ≤ 6))

theorem c751 (m : Model) : ¬ m.q 195 < 1 → ¬ 1 < m.q 204 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c756 (m : Model) : m.q 195 < 1 → m.v 33 ≤ m.v 195 → False := by
  intro h alt
  rw [perm360 m, perm362 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c760 (m : Model) : m.q 195 < 1 → m.v 24 ≤ m.v 195 → False := by
  intro h alt
  rw [perm260 m, perm263 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c764 (m : Model) : m.q 195 < 1 → m.v 21 ≤ m.v 195 → False := by
  intro h alt
  rw [perm230 m, perm236 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c765 (m : Model) : m.q 195 = 1 → ¬ m.v 21 ≤ m.v 195 → False := by
  intro h alt
  rw [perm230 m, perm236 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c768 (m : Model) : m.q 195 < 1 → m.v 24 ≤ m.v 33 → False := by
  intro h alt
  rw [perm062 m, perm063 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c771 (m : Model) : 1 < m.q 195 → m.v 33 ≤ m.v 21 → False := by
  intro h alt
  rw [perm036 m, perm032 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c772 (m : Model) : m.q 195 < 1 → m.v 21 ≤ m.v 33 → False := by
  intro h alt
  rw [perm032 m, perm036 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c773 (m : Model) : m.q 195 = 1 → ¬ m.v 21 ≤ m.v 33 → False := by
  intro h alt
  rw [perm032 m, perm036 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c775 (m : Model) : 1 < m.q 195 → m.v 24 ≤ m.v 21 → False := by
  intro h alt
  rw [perm026 m, perm023 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c776 (m : Model) : m.q 195 < 1 → m.v 21 ≤ m.v 24 → False := by
  intro h alt
  rw [perm023 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c777 (m : Model) : m.q 195 = 1 → ¬ m.v 21 ≤ m.v 24 → False := by
  intro h alt
  rw [perm023 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c782 (m : Model) : m.q 196 < 1 → m.q 196 = 1 → False := by
  intro h g
  exact h.ne g

theorem c787 (m : Model) : ¬ m.q 196 < 1 → ¬ 1 < m.q 197 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c790 (m : Model) : m.q 196 < 1 → m.v 34 ≤ m.v 196 → False := by
  intro h alt
  rw [perm370 m, perm372 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c794 (m : Model) : m.q 196 < 1 → m.v 25 ≤ m.v 196 → False := by
  intro h alt
  rw [perm270 m, perm273 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c807 (m : Model) : m.q 196 = 1 → ¬ m.v 21 ≤ m.v 34 → False := by
  intro h alt
  rw [perm032 m, perm037 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c819 (m : Model) : ¬ m.q 197 < 1 → ¬ 1 < m.q 206 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c820 (m : Model) : 1 < m.q 197 → ¬ 1 < m.q 206 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (2 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c822 (m : Model) : m.q 197 < 1 → m.v 35 ≤ m.v 197 → False := by
  intro h alt
  rw [perm380 m, perm382 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 8) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c826 (m : Model) : m.q 197 < 1 → m.v 26 ≤ m.v 197 → False := by
  intro h alt
  rw [perm280 m, perm283 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 8) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c831 (m : Model) : m.q 197 = 1 → ¬ m.v 21 ≤ m.v 197 → False := by
  intro h alt
  rw [perm230 m, perm238 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c834 (m : Model) : m.q 197 < 1 → m.v 26 ≤ m.v 35 → False := by
  intro h alt
  rw [perm082 m, perm083 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c839 (m : Model) : m.q 197 = 1 → ¬ m.v 21 ≤ m.v 35 → False := by
  intro h alt
  rw [perm032 m, perm038 m] at alt
  change m.x 0 * m.x 2 * m.x 3 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c848 (m : Model) : m.q 203 < 1 → m.q 203 = 1 → False := by
  intro h g
  exact h.ne g

theorem c851 (m : Model) : ¬ m.q 203 < 1 → ¬ 1 < m.q 284 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c856 (m : Model) : m.q 203 < 1 → m.v 41 ≤ m.v 203 → False := by
  intro h alt
  rw [perm450 m, perm452 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c860 (m : Model) : m.q 203 < 1 → m.v 23 ≤ m.v 203 → False := by
  intro h alt
  rw [perm250 m, perm254 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c864 (m : Model) : m.q 203 < 1 → m.v 22 ≤ m.v 203 → False := by
  intro h alt
  rw [perm240 m, perm245 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c868 (m : Model) : m.q 203 < 1 → m.v 23 ≤ m.v 41 → False := by
  intro h alt
  rw [perm052 m, perm054 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c872 (m : Model) : m.q 203 < 1 → m.v 22 ≤ m.v 41 → False := by
  intro h alt
  rw [perm042 m, perm045 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c876 (m : Model) : m.q 203 < 1 → m.v 22 ≤ m.v 23 → False := by
  intro h alt
  rw [perm024 m, perm025 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c879 (m : Model) : ¬ 1 < m.q 204 → ¬ m.q 204 < 1 → ¬ m.q 204 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c882 (m : Model) : m.q 204 < 1 → m.q 204 = 1 → False := by
  intro h g
  exact h.ne g

theorem c883 (m : Model) : ¬ m.q 204 < 1 → ¬ 1 < m.q 933 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c884 (m : Model) : 1 < m.q 204 → ¬ 1 < m.q 933 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 2 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6))

theorem c885 (m : Model) : ¬ m.q 204 < 1 → ¬ 1 < m.q 285 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c886 (m : Model) : 1 < m.q 204 → ¬ 1 < m.q 285 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (2 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (6 : Fin 9) ≤ 6))

theorem c887 (m : Model) : ¬ m.q 204 < 1 → ¬ 1 < m.q 213 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c892 (m : Model) : m.q 204 < 1 → m.v 42 ≤ m.v 204 → False := by
  intro h alt
  rw [perm460 m, perm462 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c896 (m : Model) : m.q 204 < 1 → m.v 24 ≤ m.v 204 → False := by
  intro h alt
  rw [perm260 m, perm264 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c900 (m : Model) : m.q 204 < 1 → m.v 22 ≤ m.v 204 → False := by
  intro h alt
  rw [perm240 m, perm246 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c901 (m : Model) : m.q 204 = 1 → ¬ m.v 22 ≤ m.v 204 → False := by
  intro h alt
  rw [perm240 m, perm246 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c904 (m : Model) : m.q 204 < 1 → m.v 24 ≤ m.v 42 → False := by
  intro h alt
  rw [perm062 m, perm064 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c908 (m : Model) : m.q 204 < 1 → m.v 22 ≤ m.v 42 → False := by
  intro h alt
  rw [perm042 m, perm046 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c909 (m : Model) : m.q 204 = 1 → ¬ m.v 22 ≤ m.v 42 → False := by
  intro h alt
  rw [perm042 m, perm046 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c911 (m : Model) : 1 < m.q 204 → m.v 24 ≤ m.v 22 → False := by
  intro h alt
  rw [perm026 m, perm024 m] at alt
  change 1 < m.x 0 * m.x 2 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c912 (m : Model) : m.q 204 < 1 → m.v 22 ≤ m.v 24 → False := by
  intro h alt
  rw [perm024 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c913 (m : Model) : m.q 204 = 1 → ¬ m.v 22 ≤ m.v 24 → False := by
  intro h alt
  rw [perm024 m, perm026 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c918 (m : Model) : m.q 205 < 1 → m.q 205 = 1 → False := by
  intro h g
  exact h.ne g

theorem c925 (m : Model) : ¬ m.q 205 < 1 → ¬ 1 < m.q 206 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c940 (m : Model) : m.q 205 < 1 → m.v 25 ≤ m.v 43 → False := by
  intro h alt
  rw [perm072 m, perm074 m] at alt
  change m.x 0 * m.x 2 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c954 (m : Model) : m.q 206 < 1 → m.q 206 = 1 → False := by
  intro h g
  exact h.ne g

theorem c957 (m : Model) : ¬ m.q 206 < 1 → ¬ 1 < m.q 287 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 2 * m.x 4 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity


end RectangularCircumradii.Signed.Nine
