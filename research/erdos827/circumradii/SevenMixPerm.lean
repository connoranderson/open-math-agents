import SevenMixBase

/-! Definitions for the seven-parameter comparison. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem perm012 (m : Model) : m.v 9 = F (m.x 0) (m.x 1) (m.x 2) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  rfl

theorem perm013 (m : Model) : m.v 10 = F (m.x 0) (m.x 1) (m.x 3) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  rfl

theorem perm014 (m : Model) : m.v 11 = F (m.x 0) (m.x 1) (m.x 4) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  rfl

theorem perm015 (m : Model) : m.v 12 = F (m.x 0) (m.x 1) (m.x 5) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  rfl

theorem perm016 (m : Model) : m.v 13 = F (m.x 0) (m.x 1) (m.x 6) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  rfl

theorem perm021 (m : Model) : m.v 9 = F (m.x 0) (m.x 2) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm023 (m : Model) : m.v 17 = F (m.x 0) (m.x 2) (m.x 3) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  rfl

theorem perm024 (m : Model) : m.v 18 = F (m.x 0) (m.x 2) (m.x 4) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  rfl

theorem perm025 (m : Model) : m.v 19 = F (m.x 0) (m.x 2) (m.x 5) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  rfl

theorem perm026 (m : Model) : m.v 20 = F (m.x 0) (m.x 2) (m.x 6) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  rfl

theorem perm031 (m : Model) : m.v 10 = F (m.x 0) (m.x 3) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm032 (m : Model) : m.v 17 = F (m.x 0) (m.x 3) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm034 (m : Model) : m.v 25 = F (m.x 0) (m.x 3) (m.x 4) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  rfl

theorem perm035 (m : Model) : m.v 26 = F (m.x 0) (m.x 3) (m.x 5) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  rfl

theorem perm036 (m : Model) : m.v 27 = F (m.x 0) (m.x 3) (m.x 6) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  rfl

theorem perm041 (m : Model) : m.v 11 = F (m.x 0) (m.x 4) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm042 (m : Model) : m.v 18 = F (m.x 0) (m.x 4) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm043 (m : Model) : m.v 25 = F (m.x 0) (m.x 4) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm045 (m : Model) : m.v 33 = F (m.x 0) (m.x 4) (m.x 5) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  rfl

theorem perm046 (m : Model) : m.v 34 = F (m.x 0) (m.x 4) (m.x 6) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  rfl

theorem perm051 (m : Model) : m.v 12 = F (m.x 0) (m.x 5) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm052 (m : Model) : m.v 19 = F (m.x 0) (m.x 5) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm053 (m : Model) : m.v 26 = F (m.x 0) (m.x 5) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm054 (m : Model) : m.v 33 = F (m.x 0) (m.x 5) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm056 (m : Model) : m.v 41 = F (m.x 0) (m.x 5) (m.x 6) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  rfl

theorem perm061 (m : Model) : m.v 13 = F (m.x 0) (m.x 6) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm062 (m : Model) : m.v 20 = F (m.x 0) (m.x 6) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm063 (m : Model) : m.v 27 = F (m.x 0) (m.x 6) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm064 (m : Model) : m.v 34 = F (m.x 0) (m.x 6) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm065 (m : Model) : m.v 41 = F (m.x 0) (m.x 6) (m.x 5) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm102 (m : Model) : m.v 9 = F (m.x 1) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm103 (m : Model) : m.v 10 = F (m.x 1) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm104 (m : Model) : m.v 11 = F (m.x 1) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm105 (m : Model) : m.v 12 = F (m.x 1) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm106 (m : Model) : m.v 13 = F (m.x 1) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm120 (m : Model) : m.v 9 = F (m.x 1) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm123 (m : Model) : m.v 66 = F (m.x 1) (m.x 2) (m.x 3) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  rfl

theorem perm124 (m : Model) : m.v 67 = F (m.x 1) (m.x 2) (m.x 4) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  rfl

theorem perm125 (m : Model) : m.v 68 = F (m.x 1) (m.x 2) (m.x 5) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  rfl

theorem perm126 (m : Model) : m.v 69 = F (m.x 1) (m.x 2) (m.x 6) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  rfl

theorem perm130 (m : Model) : m.v 10 = F (m.x 1) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm132 (m : Model) : m.v 66 = F (m.x 1) (m.x 3) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm134 (m : Model) : m.v 74 = F (m.x 1) (m.x 3) (m.x 4) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  rfl

theorem perm135 (m : Model) : m.v 75 = F (m.x 1) (m.x 3) (m.x 5) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  rfl

theorem perm136 (m : Model) : m.v 76 = F (m.x 1) (m.x 3) (m.x 6) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  rfl

theorem perm140 (m : Model) : m.v 11 = F (m.x 1) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm142 (m : Model) : m.v 67 = F (m.x 1) (m.x 4) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm143 (m : Model) : m.v 74 = F (m.x 1) (m.x 4) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm145 (m : Model) : m.v 82 = F (m.x 1) (m.x 4) (m.x 5) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  rfl

theorem perm146 (m : Model) : m.v 83 = F (m.x 1) (m.x 4) (m.x 6) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  rfl

theorem perm150 (m : Model) : m.v 12 = F (m.x 1) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm152 (m : Model) : m.v 68 = F (m.x 1) (m.x 5) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm153 (m : Model) : m.v 75 = F (m.x 1) (m.x 5) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm154 (m : Model) : m.v 82 = F (m.x 1) (m.x 5) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm156 (m : Model) : m.v 90 = F (m.x 1) (m.x 5) (m.x 6) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  rfl

theorem perm160 (m : Model) : m.v 13 = F (m.x 1) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm162 (m : Model) : m.v 69 = F (m.x 1) (m.x 6) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm163 (m : Model) : m.v 76 = F (m.x 1) (m.x 6) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm164 (m : Model) : m.v 83 = F (m.x 1) (m.x 6) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm165 (m : Model) : m.v 90 = F (m.x 1) (m.x 6) (m.x 5) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm201 (m : Model) : m.v 9 = F (m.x 2) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm203 (m : Model) : m.v 17 = F (m.x 2) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm204 (m : Model) : m.v 18 = F (m.x 2) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm205 (m : Model) : m.v 19 = F (m.x 2) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm206 (m : Model) : m.v 20 = F (m.x 2) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm210 (m : Model) : m.v 9 = F (m.x 2) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm213 (m : Model) : m.v 66 = F (m.x 2) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm214 (m : Model) : m.v 67 = F (m.x 2) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm215 (m : Model) : m.v 68 = F (m.x 2) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm216 (m : Model) : m.v 69 = F (m.x 2) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm230 (m : Model) : m.v 17 = F (m.x 2) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm231 (m : Model) : m.v 66 = F (m.x 2) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm234 (m : Model) : m.v 123 = F (m.x 2) (m.x 3) (m.x 4) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  rfl

theorem perm235 (m : Model) : m.v 124 = F (m.x 2) (m.x 3) (m.x 5) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  rfl

theorem perm236 (m : Model) : m.v 125 = F (m.x 2) (m.x 3) (m.x 6) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  rfl

theorem perm240 (m : Model) : m.v 18 = F (m.x 2) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm241 (m : Model) : m.v 67 = F (m.x 2) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm243 (m : Model) : m.v 123 = F (m.x 2) (m.x 4) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm245 (m : Model) : m.v 131 = F (m.x 2) (m.x 4) (m.x 5) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  rfl

theorem perm246 (m : Model) : m.v 132 = F (m.x 2) (m.x 4) (m.x 6) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  rfl

theorem perm250 (m : Model) : m.v 19 = F (m.x 2) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm251 (m : Model) : m.v 68 = F (m.x 2) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm253 (m : Model) : m.v 124 = F (m.x 2) (m.x 5) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm254 (m : Model) : m.v 131 = F (m.x 2) (m.x 5) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm256 (m : Model) : m.v 139 = F (m.x 2) (m.x 5) (m.x 6) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  rfl

theorem perm260 (m : Model) : m.v 20 = F (m.x 2) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm261 (m : Model) : m.v 69 = F (m.x 2) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm263 (m : Model) : m.v 125 = F (m.x 2) (m.x 6) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm264 (m : Model) : m.v 132 = F (m.x 2) (m.x 6) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm265 (m : Model) : m.v 139 = F (m.x 2) (m.x 6) (m.x 5) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm301 (m : Model) : m.v 10 = F (m.x 3) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm302 (m : Model) : m.v 17 = F (m.x 3) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm304 (m : Model) : m.v 25 = F (m.x 3) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm305 (m : Model) : m.v 26 = F (m.x 3) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm306 (m : Model) : m.v 27 = F (m.x 3) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm310 (m : Model) : m.v 10 = F (m.x 3) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm312 (m : Model) : m.v 66 = F (m.x 3) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm314 (m : Model) : m.v 74 = F (m.x 3) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm315 (m : Model) : m.v 75 = F (m.x 3) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm316 (m : Model) : m.v 76 = F (m.x 3) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm320 (m : Model) : m.v 17 = F (m.x 3) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm321 (m : Model) : m.v 66 = F (m.x 3) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm324 (m : Model) : m.v 123 = F (m.x 3) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm325 (m : Model) : m.v 124 = F (m.x 3) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm326 (m : Model) : m.v 125 = F (m.x 3) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm340 (m : Model) : m.v 25 = F (m.x 3) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm341 (m : Model) : m.v 74 = F (m.x 3) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm342 (m : Model) : m.v 123 = F (m.x 3) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm345 (m : Model) : m.v 180 = F (m.x 3) (m.x 4) (m.x 5) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  rfl

theorem perm346 (m : Model) : m.v 181 = F (m.x 3) (m.x 4) (m.x 6) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  rfl

theorem perm350 (m : Model) : m.v 26 = F (m.x 3) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm351 (m : Model) : m.v 75 = F (m.x 3) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm352 (m : Model) : m.v 124 = F (m.x 3) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm354 (m : Model) : m.v 180 = F (m.x 3) (m.x 5) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm356 (m : Model) : m.v 188 = F (m.x 3) (m.x 5) (m.x 6) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  rfl

theorem perm360 (m : Model) : m.v 27 = F (m.x 3) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm361 (m : Model) : m.v 76 = F (m.x 3) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm362 (m : Model) : m.v 125 = F (m.x 3) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm364 (m : Model) : m.v 181 = F (m.x 3) (m.x 6) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm365 (m : Model) : m.v 188 = F (m.x 3) (m.x 6) (m.x 5) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm401 (m : Model) : m.v 11 = F (m.x 4) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm402 (m : Model) : m.v 18 = F (m.x 4) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm403 (m : Model) : m.v 25 = F (m.x 4) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm405 (m : Model) : m.v 33 = F (m.x 4) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm406 (m : Model) : m.v 34 = F (m.x 4) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm410 (m : Model) : m.v 11 = F (m.x 4) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm412 (m : Model) : m.v 67 = F (m.x 4) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm413 (m : Model) : m.v 74 = F (m.x 4) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm415 (m : Model) : m.v 82 = F (m.x 4) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm416 (m : Model) : m.v 83 = F (m.x 4) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm420 (m : Model) : m.v 18 = F (m.x 4) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm421 (m : Model) : m.v 67 = F (m.x 4) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm423 (m : Model) : m.v 123 = F (m.x 4) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm425 (m : Model) : m.v 131 = F (m.x 4) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm426 (m : Model) : m.v 132 = F (m.x 4) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm430 (m : Model) : m.v 25 = F (m.x 4) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm431 (m : Model) : m.v 74 = F (m.x 4) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm432 (m : Model) : m.v 123 = F (m.x 4) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm435 (m : Model) : m.v 180 = F (m.x 4) (m.x 3) (m.x 5) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm436 (m : Model) : m.v 181 = F (m.x 4) (m.x 3) (m.x 6) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm450 (m : Model) : m.v 33 = F (m.x 4) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm451 (m : Model) : m.v 82 = F (m.x 4) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm452 (m : Model) : m.v 131 = F (m.x 4) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm453 (m : Model) : m.v 180 = F (m.x 4) (m.x 5) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm456 (m : Model) : m.v 237 = F (m.x 4) (m.x 5) (m.x 6) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  rfl

theorem perm460 (m : Model) : m.v 34 = F (m.x 4) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm461 (m : Model) : m.v 83 = F (m.x 4) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm462 (m : Model) : m.v 132 = F (m.x 4) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm463 (m : Model) : m.v 181 = F (m.x 4) (m.x 6) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm465 (m : Model) : m.v 237 = F (m.x 4) (m.x 6) (m.x 5) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm501 (m : Model) : m.v 12 = F (m.x 5) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm502 (m : Model) : m.v 19 = F (m.x 5) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm503 (m : Model) : m.v 26 = F (m.x 5) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm504 (m : Model) : m.v 33 = F (m.x 5) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm506 (m : Model) : m.v 41 = F (m.x 5) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm510 (m : Model) : m.v 12 = F (m.x 5) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm512 (m : Model) : m.v 68 = F (m.x 5) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm513 (m : Model) : m.v 75 = F (m.x 5) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm514 (m : Model) : m.v 82 = F (m.x 5) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm516 (m : Model) : m.v 90 = F (m.x 5) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm520 (m : Model) : m.v 19 = F (m.x 5) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm521 (m : Model) : m.v 68 = F (m.x 5) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm523 (m : Model) : m.v 124 = F (m.x 5) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm524 (m : Model) : m.v 131 = F (m.x 5) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm526 (m : Model) : m.v 139 = F (m.x 5) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm530 (m : Model) : m.v 26 = F (m.x 5) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm531 (m : Model) : m.v 75 = F (m.x 5) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm532 (m : Model) : m.v 124 = F (m.x 5) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm534 (m : Model) : m.v 180 = F (m.x 5) (m.x 3) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm536 (m : Model) : m.v 188 = F (m.x 5) (m.x 3) (m.x 6) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm540 (m : Model) : m.v 33 = F (m.x 5) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm541 (m : Model) : m.v 82 = F (m.x 5) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm542 (m : Model) : m.v 131 = F (m.x 5) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm543 (m : Model) : m.v 180 = F (m.x 5) (m.x 4) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm546 (m : Model) : m.v 237 = F (m.x 5) (m.x 4) (m.x 6) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm560 (m : Model) : m.v 41 = F (m.x 5) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm561 (m : Model) : m.v 90 = F (m.x 5) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm562 (m : Model) : m.v 139 = F (m.x 5) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm563 (m : Model) : m.v 188 = F (m.x 5) (m.x 6) (m.x 3) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm564 (m : Model) : m.v 237 = F (m.x 5) (m.x 6) (m.x 4) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm601 (m : Model) : m.v 13 = F (m.x 6) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm602 (m : Model) : m.v 20 = F (m.x 6) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm603 (m : Model) : m.v 27 = F (m.x 6) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm604 (m : Model) : m.v 34 = F (m.x 6) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm605 (m : Model) : m.v 41 = F (m.x 6) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm610 (m : Model) : m.v 13 = F (m.x 6) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm612 (m : Model) : m.v 69 = F (m.x 6) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm613 (m : Model) : m.v 76 = F (m.x 6) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm614 (m : Model) : m.v 83 = F (m.x 6) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm615 (m : Model) : m.v 90 = F (m.x 6) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm620 (m : Model) : m.v 20 = F (m.x 6) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm621 (m : Model) : m.v 69 = F (m.x 6) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm623 (m : Model) : m.v 125 = F (m.x 6) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm624 (m : Model) : m.v 132 = F (m.x 6) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm625 (m : Model) : m.v 139 = F (m.x 6) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm630 (m : Model) : m.v 27 = F (m.x 6) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm631 (m : Model) : m.v 76 = F (m.x 6) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm632 (m : Model) : m.v 125 = F (m.x 6) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm634 (m : Model) : m.v 181 = F (m.x 6) (m.x 3) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm635 (m : Model) : m.v 188 = F (m.x 6) (m.x 3) (m.x 5) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm640 (m : Model) : m.v 34 = F (m.x 6) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm641 (m : Model) : m.v 83 = F (m.x 6) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm642 (m : Model) : m.v 132 = F (m.x 6) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm643 (m : Model) : m.v 181 = F (m.x 6) (m.x 4) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm645 (m : Model) : m.v 237 = F (m.x 6) (m.x 4) (m.x 5) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm650 (m : Model) : m.v 41 = F (m.x 6) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm651 (m : Model) : m.v 90 = F (m.x 6) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm652 (m : Model) : m.v 139 = F (m.x 6) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm653 (m : Model) : m.v 188 = F (m.x 6) (m.x 5) (m.x 3) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

theorem perm654 (m : Model) : m.v 237 = F (m.x 6) (m.x 5) (m.x 4) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]


end RectangularCircumradii.Signed.SevenMix
