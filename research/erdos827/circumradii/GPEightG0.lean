import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4 (m : Model) : m.q 83 < 1 → m.q 83 = 1 → False := by
  intro h g
  exact h.ne g

theorem c5 (m : Model) : ¬ m.q 83 < 1 → ¬ 1 < m.q 84 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 4 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c8 (m : Model) : m.q 83 < 1 → m.v 19 ≤ m.v 83 → False := by
  intro h alt
  rw [perm230 m, perm231 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c12 (m : Model) : m.q 83 < 1 → m.v 11 ≤ m.v 83 → False := by
  intro h alt
  rw [perm130 m, perm132 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c16 (m : Model) : m.q 83 < 1 → m.v 10 ≤ m.v 83 → False := by
  intro h alt
  rw [perm120 m, perm123 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c20 (m : Model) : m.q 83 < 1 → m.v 11 ≤ m.v 19 → False := by
  intro h alt
  rw [perm031 m, perm032 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c24 (m : Model) : m.q 83 < 1 → m.v 10 ≤ m.v 19 → False := by
  intro h alt
  rw [perm021 m, perm023 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c28 (m : Model) : m.q 83 < 1 → m.v 10 ≤ m.v 11 → False := by
  intro h alt
  rw [perm012 m, perm013 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c34 (m : Model) : m.q 84 < 1 → m.q 84 = 1 → False := by
  intro h g
  exact h.ne g

theorem c35 (m : Model) : ¬ m.q 84 < 1 → ¬ 1 < m.q 92 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 4 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c40 (m : Model) : m.q 84 < 1 → m.v 20 ≤ m.v 84 → False := by
  intro h alt
  rw [perm240 m, perm241 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c44 (m : Model) : m.q 84 < 1 → m.v 12 ≤ m.v 84 → False := by
  intro h alt
  rw [perm140 m, perm142 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c48 (m : Model) : m.q 84 < 1 → m.v 10 ≤ m.v 84 → False := by
  intro h alt
  rw [perm120 m, perm124 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c52 (m : Model) : m.q 84 < 1 → m.v 12 ≤ m.v 20 → False := by
  intro h alt
  rw [perm041 m, perm042 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c56 (m : Model) : m.q 84 < 1 → m.v 10 ≤ m.v 20 → False := by
  intro h alt
  rw [perm021 m, perm024 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c60 (m : Model) : m.q 84 < 1 → m.v 10 ≤ m.v 12 → False := by
  intro h alt
  rw [perm012 m, perm014 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c67 (m : Model) : ¬ m.q 85 < 1 → ¬ 1 < m.q 93 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c69 (m : Model) : ¬ m.q 85 < 1 → ¬ 1 < m.q 86 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c72 (m : Model) : m.q 85 < 1 → m.v 21 ≤ m.v 85 → False := by
  intro h alt
  rw [perm250 m, perm251 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c76 (m : Model) : m.q 85 < 1 → m.v 13 ≤ m.v 85 → False := by
  intro h alt
  rw [perm150 m, perm152 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c81 (m : Model) : m.q 85 = 1 → ¬ m.v 10 ≤ m.v 85 → False := by
  intro h alt
  rw [perm120 m, perm125 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c84 (m : Model) : m.q 85 < 1 → m.v 13 ≤ m.v 21 → False := by
  intro h alt
  rw [perm051 m, perm052 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c89 (m : Model) : m.q 85 = 1 → ¬ m.v 10 ≤ m.v 21 → False := by
  intro h alt
  rw [perm021 m, perm025 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c95 (m : Model) : ¬ 1 < m.q 86 → ¬ m.q 86 < 1 → ¬ m.q 86 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c98 (m : Model) : m.q 86 < 1 → m.q 86 = 1 → False := by
  intro h g
  exact h.ne g

theorem c99 (m : Model) : ¬ m.q 86 < 1 → ¬ 1 < m.q 94 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c101 (m : Model) : ¬ m.q 86 < 1 → ¬ 1 < m.q 87 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c102 (m : Model) : 1 < m.q 86 → ¬ 1 < m.q 87 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 2) (by decide : (6 : Fin 8) ≤ 7))

theorem c104 (m : Model) : m.q 86 < 1 → m.v 22 ≤ m.v 86 → False := by
  intro h alt
  rw [perm260 m, perm261 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c108 (m : Model) : m.q 86 < 1 → m.v 14 ≤ m.v 86 → False := by
  intro h alt
  rw [perm160 m, perm162 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c113 (m : Model) : m.q 86 = 1 → ¬ m.v 10 ≤ m.v 86 → False := by
  intro h alt
  rw [perm120 m, perm126 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c116 (m : Model) : m.q 86 < 1 → m.v 14 ≤ m.v 22 → False := by
  intro h alt
  rw [perm061 m, perm062 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c119 (m : Model) : 1 < m.q 86 → m.v 22 ≤ m.v 10 → False := by
  intro h alt
  rw [perm026 m, perm021 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c121 (m : Model) : m.q 86 = 1 → ¬ m.v 10 ≤ m.v 22 → False := by
  intro h alt
  rw [perm021 m, perm026 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c124 (m : Model) : m.q 86 < 1 → m.v 10 ≤ m.v 14 → False := by
  intro h alt
  rw [perm012 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c125 (m : Model) : m.q 86 = 1 → ¬ m.v 10 ≤ m.v 14 → False := by
  intro h alt
  rw [perm012 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c127 (m : Model) : ¬ 1 < m.q 87 → ¬ m.q 87 < 1 → ¬ m.q 87 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c130 (m : Model) : m.q 87 < 1 → m.q 87 = 1 → False := by
  intro h g
  exact h.ne g

theorem c131 (m : Model) : ¬ m.q 87 < 1 → ¬ 1 < m.q 95 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c132 (m : Model) : 1 < m.q 87 → ¬ 1 < m.q 95 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (2 : Fin 8) ≤ 3) (by decide : (7 : Fin 8) ≤ 7))

theorem c134 (m : Model) : m.q 87 < 1 → m.v 23 ≤ m.v 87 → False := by
  intro h alt
  rw [perm270 m, perm271 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c135 (m : Model) : m.q 87 = 1 → ¬ m.v 23 ≤ m.v 87 → False := by
  intro h alt
  rw [perm270 m, perm271 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c138 (m : Model) : m.q 87 < 1 → m.v 15 ≤ m.v 87 → False := by
  intro h alt
  rw [perm170 m, perm172 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c143 (m : Model) : m.q 87 = 1 → ¬ m.v 10 ≤ m.v 87 → False := by
  intro h alt
  rw [perm120 m, perm127 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c146 (m : Model) : m.q 87 < 1 → m.v 15 ≤ m.v 23 → False := by
  intro h alt
  rw [perm071 m, perm072 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c149 (m : Model) : 1 < m.q 87 → m.v 23 ≤ m.v 10 → False := by
  intro h alt
  rw [perm027 m, perm021 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c150 (m : Model) : m.q 87 < 1 → m.v 10 ≤ m.v 23 → False := by
  intro h alt
  rw [perm021 m, perm027 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c151 (m : Model) : m.q 87 = 1 → ¬ m.v 10 ≤ m.v 23 → False := by
  intro h alt
  rw [perm021 m, perm027 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c153 (m : Model) : 1 < m.q 87 → m.v 15 ≤ m.v 10 → False := by
  intro h alt
  rw [perm017 m, perm012 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c154 (m : Model) : m.q 87 < 1 → m.v 10 ≤ m.v 15 → False := by
  intro h alt
  rw [perm012 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.ord (by decide : (2 : Fin 8)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c155 (m : Model) : m.q 87 = 1 → ¬ m.v 10 ≤ m.v 15 → False := by
  intro h alt
  rw [perm012 m, perm017 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c160 (m : Model) : m.q 92 < 1 → m.q 92 = 1 → False := by
  intro h g
  exact h.ne g

theorem c161 (m : Model) : ¬ m.q 92 < 1 → ¬ 1 < m.q 156 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 4 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c166 (m : Model) : m.q 92 < 1 → m.v 28 ≤ m.v 92 → False := by
  intro h alt
  rw [perm340 m, perm341 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c170 (m : Model) : m.q 92 < 1 → m.v 12 ≤ m.v 92 → False := by
  intro h alt
  rw [perm140 m, perm143 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c174 (m : Model) : m.q 92 < 1 → m.v 11 ≤ m.v 92 → False := by
  intro h alt
  rw [perm130 m, perm134 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c178 (m : Model) : m.q 92 < 1 → m.v 12 ≤ m.v 28 → False := by
  intro h alt
  rw [perm041 m, perm043 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c182 (m : Model) : m.q 92 < 1 → m.v 11 ≤ m.v 28 → False := by
  intro h alt
  rw [perm031 m, perm034 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c186 (m : Model) : m.q 92 < 1 → m.v 11 ≤ m.v 12 → False := by
  intro h alt
  rw [perm013 m, perm014 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 8)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c192 (m : Model) : m.q 93 < 1 → m.q 93 = 1 → False := by
  intro h g
  exact h.ne g

theorem c193 (m : Model) : ¬ m.q 93 < 1 → ¬ 1 < m.q 157 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c194 (m : Model) : 1 < m.q 93 → ¬ 1 < m.q 157 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 2) (by decide : (3 : Fin 8) ≤ 3) (by decide : (5 : Fin 8) ≤ 5))

theorem c195 (m : Model) : ¬ m.q 93 < 1 → ¬ 1 < m.q 101 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c196 (m : Model) : 1 < m.q 93 → ¬ 1 < m.q 101 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 5 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 8) ≤ 0) (by decide : (1 : Fin 8) ≤ 1) (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5))

theorem c197 (m : Model) : ¬ m.q 93 < 1 → ¬ 1 < m.q 94 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c200 (m : Model) : m.q 93 < 1 → m.v 29 ≤ m.v 93 → False := by
  intro h alt
  rw [perm350 m, perm351 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c204 (m : Model) : m.q 93 < 1 → m.v 13 ≤ m.v 93 → False := by
  intro h alt
  rw [perm150 m, perm153 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c208 (m : Model) : m.q 93 < 1 → m.v 11 ≤ m.v 93 → False := by
  intro h alt
  rw [perm130 m, perm135 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 8)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c209 (m : Model) : m.q 93 = 1 → ¬ m.v 11 ≤ m.v 93 → False := by
  intro h alt
  rw [perm130 m, perm135 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c212 (m : Model) : m.q 93 < 1 → m.v 13 ≤ m.v 29 → False := by
  intro h alt
  rw [perm051 m, perm053 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 8)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt


end RectangularCircumradii.Signed.GPEight
