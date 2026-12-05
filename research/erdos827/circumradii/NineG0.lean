import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4 (m : Model) : m.q 102 < 1 → m.q 102 = 1 → False := by
  intro h g
  exact h.ne g

theorem c5 (m : Model) : ¬ m.q 102 < 1 → ¬ 1 < m.q 103 → False := by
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

theorem c8 (m : Model) : m.q 102 < 1 → m.v 21 ≤ m.v 102 → False := by
  intro h alt
  rw [perm230 m, perm231 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c20 (m : Model) : m.q 102 < 1 → m.v 12 ≤ m.v 21 → False := by
  intro h alt
  rw [perm031 m, perm032 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c24 (m : Model) : m.q 102 < 1 → m.v 11 ≤ m.v 21 → False := by
  intro h alt
  rw [perm021 m, perm023 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c28 (m : Model) : m.q 102 < 1 → m.v 11 ≤ m.v 12 → False := by
  intro h alt
  rw [perm012 m, perm013 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 3 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c34 (m : Model) : m.q 103 < 1 → m.q 103 = 1 → False := by
  intro h g
  exact h.ne g

theorem c37 (m : Model) : ¬ m.q 103 < 1 → ¬ 1 < m.q 104 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c40 (m : Model) : m.q 103 < 1 → m.v 22 ≤ m.v 103 → False := by
  intro h alt
  rw [perm240 m, perm241 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c44 (m : Model) : m.q 103 < 1 → m.v 13 ≤ m.v 103 → False := by
  intro h alt
  rw [perm140 m, perm142 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c48 (m : Model) : m.q 103 < 1 → m.v 11 ≤ m.v 103 → False := by
  intro h alt
  rw [perm120 m, perm124 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c52 (m : Model) : m.q 103 < 1 → m.v 13 ≤ m.v 22 → False := by
  intro h alt
  rw [perm041 m, perm042 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c56 (m : Model) : m.q 103 < 1 → m.v 11 ≤ m.v 22 → False := by
  intro h alt
  rw [perm021 m, perm024 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c60 (m : Model) : m.q 103 < 1 → m.v 11 ≤ m.v 13 → False := by
  intro h alt
  rw [perm012 m, perm014 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c66 (m : Model) : m.q 104 < 1 → m.q 104 = 1 → False := by
  intro h g
  exact h.ne g

theorem c67 (m : Model) : ¬ m.q 104 < 1 → ¬ 1 < m.q 113 → False := by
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

theorem c72 (m : Model) : m.q 104 < 1 → m.v 23 ≤ m.v 104 → False := by
  intro h alt
  rw [perm250 m, perm251 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c76 (m : Model) : m.q 104 < 1 → m.v 14 ≤ m.v 104 → False := by
  intro h alt
  rw [perm150 m, perm152 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c80 (m : Model) : m.q 104 < 1 → m.v 11 ≤ m.v 104 → False := by
  intro h alt
  rw [perm120 m, perm125 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c84 (m : Model) : m.q 104 < 1 → m.v 14 ≤ m.v 23 → False := by
  intro h alt
  rw [perm051 m, perm052 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c88 (m : Model) : m.q 104 < 1 → m.v 11 ≤ m.v 23 → False := by
  intro h alt
  rw [perm021 m, perm025 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c95 (m : Model) : ¬ 1 < m.q 105 → ¬ m.q 105 < 1 → ¬ m.q 105 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c98 (m : Model) : m.q 105 < 1 → m.q 105 = 1 → False := by
  intro h g
  exact h.ne g

theorem c99 (m : Model) : ¬ m.q 105 < 1 → ¬ 1 < m.q 114 → False := by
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

theorem c101 (m : Model) : ¬ m.q 105 < 1 → ¬ 1 < m.q 106 → False := by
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

theorem c104 (m : Model) : m.q 105 < 1 → m.v 24 ≤ m.v 105 → False := by
  intro h alt
  rw [perm260 m, perm261 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c108 (m : Model) : m.q 105 < 1 → m.v 15 ≤ m.v 105 → False := by
  intro h alt
  rw [perm160 m, perm162 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c111 (m : Model) : 1 < m.q 105 → m.v 105 ≤ m.v 11 → False := by
  intro h alt
  rw [perm126 m, perm120 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c112 (m : Model) : m.q 105 < 1 → m.v 11 ≤ m.v 105 → False := by
  intro h alt
  rw [perm120 m, perm126 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c113 (m : Model) : m.q 105 = 1 → ¬ m.v 11 ≤ m.v 105 → False := by
  intro h alt
  rw [perm120 m, perm126 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c116 (m : Model) : m.q 105 < 1 → m.v 15 ≤ m.v 24 → False := by
  intro h alt
  rw [perm061 m, perm062 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c119 (m : Model) : 1 < m.q 105 → m.v 24 ≤ m.v 11 → False := by
  intro h alt
  rw [perm026 m, perm021 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 2 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c120 (m : Model) : m.q 105 < 1 → m.v 11 ≤ m.v 24 → False := by
  intro h alt
  rw [perm021 m, perm026 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c121 (m : Model) : m.q 105 = 1 → ¬ m.v 11 ≤ m.v 24 → False := by
  intro h alt
  rw [perm021 m, perm026 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c124 (m : Model) : m.q 105 < 1 → m.v 11 ≤ m.v 15 → False := by
  intro h alt
  rw [perm012 m, perm016 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.ord (by decide : (2 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c134 (m : Model) : 1 < m.q 106 → ¬ 1 < m.q 107 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 2 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 2) (by decide : (7 : Fin 9) ≤ 8))

theorem c145 (m : Model) : m.q 106 = 1 → ¬ m.v 11 ≤ m.v 106 → False := by
  intro h alt
  rw [perm120 m, perm127 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c163 (m : Model) : ¬ m.q 107 < 1 → ¬ 1 < m.q 116 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 2 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c164 (m : Model) : 1 < m.q 107 → ¬ 1 < m.q 116 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 1) (by decide : (2 : Fin 9) ≤ 3) (by decide : (8 : Fin 9) ≤ 8))

theorem c175 (m : Model) : m.q 107 = 1 → ¬ m.v 11 ≤ m.v 107 → False := by
  intro h alt
  rw [perm120 m, perm128 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 8) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c178 (m : Model) : m.q 107 < 1 → m.v 17 ≤ m.v 26 → False := by
  intro h alt
  rw [perm081 m, perm082 m] at alt
  change m.x 0 * m.x 1 * m.x 2 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 2) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<2))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c192 (m : Model) : m.q 112 < 1 → m.q 112 = 1 → False := by
  intro h g
  exact h.ne g

theorem c195 (m : Model) : ¬ m.q 112 < 1 → ¬ 1 < m.q 113 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 5 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c198 (m : Model) : m.q 112 < 1 → m.v 31 ≤ m.v 112 → False := by
  intro h alt
  rw [perm340 m, perm341 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c202 (m : Model) : m.q 112 < 1 → m.v 13 ≤ m.v 112 → False := by
  intro h alt
  rw [perm140 m, perm143 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c206 (m : Model) : m.q 112 < 1 → m.v 12 ≤ m.v 112 → False := by
  intro h alt
  rw [perm130 m, perm134 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c210 (m : Model) : m.q 112 < 1 → m.v 13 ≤ m.v 31 → False := by
  intro h alt
  rw [perm041 m, perm043 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c214 (m : Model) : m.q 112 < 1 → m.v 12 ≤ m.v 31 → False := by
  intro h alt
  rw [perm031 m, perm034 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c218 (m : Model) : m.q 112 < 1 → m.v 12 ≤ m.v 13 → False := by
  intro h alt
  rw [perm013 m, perm014 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 4 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c224 (m : Model) : m.q 113 < 1 → m.q 113 = 1 → False := by
  intro h g
  exact h.ne g

theorem c227 (m : Model) : ¬ m.q 113 < 1 → ¬ 1 < m.q 122 → False := by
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

theorem c232 (m : Model) : m.q 113 < 1 → m.v 32 ≤ m.v 113 → False := by
  intro h alt
  rw [perm350 m, perm351 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c236 (m : Model) : m.q 113 < 1 → m.v 14 ≤ m.v 113 → False := by
  intro h alt
  rw [perm150 m, perm153 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c240 (m : Model) : m.q 113 < 1 → m.v 12 ≤ m.v 113 → False := by
  intro h alt
  rw [perm130 m, perm135 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c244 (m : Model) : m.q 113 < 1 → m.v 14 ≤ m.v 32 → False := by
  intro h alt
  rw [perm051 m, perm053 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c248 (m : Model) : m.q 113 < 1 → m.v 12 ≤ m.v 32 → False := by
  intro h alt
  rw [perm031 m, perm035 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c252 (m : Model) : m.q 113 < 1 → m.v 12 ≤ m.v 14 → False := by
  intro h alt
  rw [perm013 m, perm015 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 5 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c255 (m : Model) : ¬ 1 < m.q 114 → ¬ m.q 114 < 1 → ¬ m.q 114 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c258 (m : Model) : m.q 114 < 1 → m.q 114 = 1 → False := by
  intro h g
  exact h.ne g

theorem c259 (m : Model) : ¬ m.q 114 < 1 → ¬ 1 < m.q 195 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp2 := m.hp 2
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c260 (m : Model) : 1 < m.q 114 → ¬ 1 < m.q 195 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 2 * m.x 3 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (1 : Fin 9) ≤ 2) (by decide : (3 : Fin 9) ≤ 3) (by decide : (6 : Fin 9) ≤ 6))

theorem c261 (m : Model) : ¬ m.q 114 < 1 → ¬ 1 < m.q 123 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 4 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c263 (m : Model) : ¬ m.q 114 < 1 → ¬ 1 < m.q 115 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 1 * m.x 3 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c266 (m : Model) : m.q 114 < 1 → m.v 33 ≤ m.v 114 → False := by
  intro h alt
  rw [perm360 m, perm361 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<1))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c270 (m : Model) : m.q 114 < 1 → m.v 15 ≤ m.v 114 → False := by
  intro h alt
  rw [perm160 m, perm163 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c273 (m : Model) : 1 < m.q 114 → m.v 114 ≤ m.v 12 → False := by
  intro h alt
  rw [perm136 m, perm130 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c275 (m : Model) : m.q 114 = 1 → ¬ m.v 12 ≤ m.v 114 → False := by
  intro h alt
  rw [perm130 m, perm136 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c278 (m : Model) : m.q 114 < 1 → m.v 15 ≤ m.v 33 → False := by
  intro h alt
  rw [perm061 m, perm063 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c281 (m : Model) : 1 < m.q 114 → m.v 33 ≤ m.v 12 → False := by
  intro h alt
  rw [perm036 m, perm031 m] at alt
  change 1 < m.x 0 * m.x 1 * m.x 3 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.ord (by decide : (1 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c283 (m : Model) : m.q 114 = 1 → ¬ m.v 12 ≤ m.v 33 → False := by
  intro h alt
  rw [perm031 m, perm036 m] at alt
  change m.x 0 * m.x 1 * m.x 3 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge


end RectangularCircumradii.Signed.Nine
