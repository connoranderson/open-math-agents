import EightBase

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem perm012 (m : Model) : m.v 10 = F (m.x 0) (m.x 1) (m.x 2) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  rfl
theorem perm013 (m : Model) : m.v 11 = F (m.x 0) (m.x 1) (m.x 3) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  rfl
theorem perm014 (m : Model) : m.v 12 = F (m.x 0) (m.x 1) (m.x 4) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  rfl
theorem perm015 (m : Model) : m.v 13 = F (m.x 0) (m.x 1) (m.x 5) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  rfl
theorem perm016 (m : Model) : m.v 14 = F (m.x 0) (m.x 1) (m.x 6) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  rfl
theorem perm017 (m : Model) : m.v 15 = F (m.x 0) (m.x 1) (m.x 7) := by
  change F (m.x 0) (m.x 1) (m.x 7) = _
  rfl
theorem perm021 (m : Model) : m.v 10 = F (m.x 0) (m.x 2) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm023 (m : Model) : m.v 19 = F (m.x 0) (m.x 2) (m.x 3) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  rfl
theorem perm024 (m : Model) : m.v 20 = F (m.x 0) (m.x 2) (m.x 4) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  rfl
theorem perm025 (m : Model) : m.v 21 = F (m.x 0) (m.x 2) (m.x 5) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  rfl
theorem perm026 (m : Model) : m.v 22 = F (m.x 0) (m.x 2) (m.x 6) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  rfl
theorem perm027 (m : Model) : m.v 23 = F (m.x 0) (m.x 2) (m.x 7) := by
  change F (m.x 0) (m.x 2) (m.x 7) = _
  rfl
theorem perm031 (m : Model) : m.v 11 = F (m.x 0) (m.x 3) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm032 (m : Model) : m.v 19 = F (m.x 0) (m.x 3) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm034 (m : Model) : m.v 28 = F (m.x 0) (m.x 3) (m.x 4) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  rfl
theorem perm035 (m : Model) : m.v 29 = F (m.x 0) (m.x 3) (m.x 5) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  rfl
theorem perm036 (m : Model) : m.v 30 = F (m.x 0) (m.x 3) (m.x 6) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  rfl
theorem perm037 (m : Model) : m.v 31 = F (m.x 0) (m.x 3) (m.x 7) := by
  change F (m.x 0) (m.x 3) (m.x 7) = _
  rfl
theorem perm041 (m : Model) : m.v 12 = F (m.x 0) (m.x 4) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm042 (m : Model) : m.v 20 = F (m.x 0) (m.x 4) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm043 (m : Model) : m.v 28 = F (m.x 0) (m.x 4) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm045 (m : Model) : m.v 37 = F (m.x 0) (m.x 4) (m.x 5) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  rfl
theorem perm046 (m : Model) : m.v 38 = F (m.x 0) (m.x 4) (m.x 6) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  rfl
theorem perm047 (m : Model) : m.v 39 = F (m.x 0) (m.x 4) (m.x 7) := by
  change F (m.x 0) (m.x 4) (m.x 7) = _
  rfl
theorem perm051 (m : Model) : m.v 13 = F (m.x 0) (m.x 5) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm052 (m : Model) : m.v 21 = F (m.x 0) (m.x 5) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm053 (m : Model) : m.v 29 = F (m.x 0) (m.x 5) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm054 (m : Model) : m.v 37 = F (m.x 0) (m.x 5) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm056 (m : Model) : m.v 46 = F (m.x 0) (m.x 5) (m.x 6) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  rfl
theorem perm057 (m : Model) : m.v 47 = F (m.x 0) (m.x 5) (m.x 7) := by
  change F (m.x 0) (m.x 5) (m.x 7) = _
  rfl
theorem perm061 (m : Model) : m.v 14 = F (m.x 0) (m.x 6) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm062 (m : Model) : m.v 22 = F (m.x 0) (m.x 6) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm063 (m : Model) : m.v 30 = F (m.x 0) (m.x 6) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm064 (m : Model) : m.v 38 = F (m.x 0) (m.x 6) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm065 (m : Model) : m.v 46 = F (m.x 0) (m.x 6) (m.x 5) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm067 (m : Model) : m.v 55 = F (m.x 0) (m.x 6) (m.x 7) := by
  change F (m.x 0) (m.x 6) (m.x 7) = _
  rfl
theorem perm071 (m : Model) : m.v 15 = F (m.x 0) (m.x 7) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm072 (m : Model) : m.v 23 = F (m.x 0) (m.x 7) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm073 (m : Model) : m.v 31 = F (m.x 0) (m.x 7) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm074 (m : Model) : m.v 39 = F (m.x 0) (m.x 7) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm075 (m : Model) : m.v 47 = F (m.x 0) (m.x 7) (m.x 5) := by
  change F (m.x 0) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm076 (m : Model) : m.v 55 = F (m.x 0) (m.x 7) (m.x 6) := by
  change F (m.x 0) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm102 (m : Model) : m.v 10 = F (m.x 1) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm103 (m : Model) : m.v 11 = F (m.x 1) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm104 (m : Model) : m.v 12 = F (m.x 1) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm105 (m : Model) : m.v 13 = F (m.x 1) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm106 (m : Model) : m.v 14 = F (m.x 1) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm107 (m : Model) : m.v 15 = F (m.x 1) (m.x 0) (m.x 7) := by
  change F (m.x 0) (m.x 1) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm120 (m : Model) : m.v 10 = F (m.x 1) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm123 (m : Model) : m.v 83 = F (m.x 1) (m.x 2) (m.x 3) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  rfl
theorem perm124 (m : Model) : m.v 84 = F (m.x 1) (m.x 2) (m.x 4) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  rfl
theorem perm125 (m : Model) : m.v 85 = F (m.x 1) (m.x 2) (m.x 5) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  rfl
theorem perm126 (m : Model) : m.v 86 = F (m.x 1) (m.x 2) (m.x 6) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  rfl
theorem perm127 (m : Model) : m.v 87 = F (m.x 1) (m.x 2) (m.x 7) := by
  change F (m.x 1) (m.x 2) (m.x 7) = _
  rfl
theorem perm130 (m : Model) : m.v 11 = F (m.x 1) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm132 (m : Model) : m.v 83 = F (m.x 1) (m.x 3) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm134 (m : Model) : m.v 92 = F (m.x 1) (m.x 3) (m.x 4) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  rfl
theorem perm135 (m : Model) : m.v 93 = F (m.x 1) (m.x 3) (m.x 5) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  rfl
theorem perm136 (m : Model) : m.v 94 = F (m.x 1) (m.x 3) (m.x 6) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  rfl
theorem perm137 (m : Model) : m.v 95 = F (m.x 1) (m.x 3) (m.x 7) := by
  change F (m.x 1) (m.x 3) (m.x 7) = _
  rfl
theorem perm140 (m : Model) : m.v 12 = F (m.x 1) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm142 (m : Model) : m.v 84 = F (m.x 1) (m.x 4) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm143 (m : Model) : m.v 92 = F (m.x 1) (m.x 4) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm145 (m : Model) : m.v 101 = F (m.x 1) (m.x 4) (m.x 5) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  rfl
theorem perm146 (m : Model) : m.v 102 = F (m.x 1) (m.x 4) (m.x 6) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  rfl
theorem perm147 (m : Model) : m.v 103 = F (m.x 1) (m.x 4) (m.x 7) := by
  change F (m.x 1) (m.x 4) (m.x 7) = _
  rfl
theorem perm150 (m : Model) : m.v 13 = F (m.x 1) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm152 (m : Model) : m.v 85 = F (m.x 1) (m.x 5) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm153 (m : Model) : m.v 93 = F (m.x 1) (m.x 5) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm154 (m : Model) : m.v 101 = F (m.x 1) (m.x 5) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm156 (m : Model) : m.v 110 = F (m.x 1) (m.x 5) (m.x 6) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  rfl
theorem perm157 (m : Model) : m.v 111 = F (m.x 1) (m.x 5) (m.x 7) := by
  change F (m.x 1) (m.x 5) (m.x 7) = _
  rfl
theorem perm160 (m : Model) : m.v 14 = F (m.x 1) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm162 (m : Model) : m.v 86 = F (m.x 1) (m.x 6) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm163 (m : Model) : m.v 94 = F (m.x 1) (m.x 6) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm164 (m : Model) : m.v 102 = F (m.x 1) (m.x 6) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm165 (m : Model) : m.v 110 = F (m.x 1) (m.x 6) (m.x 5) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm167 (m : Model) : m.v 119 = F (m.x 1) (m.x 6) (m.x 7) := by
  change F (m.x 1) (m.x 6) (m.x 7) = _
  rfl
theorem perm170 (m : Model) : m.v 15 = F (m.x 1) (m.x 7) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm172 (m : Model) : m.v 87 = F (m.x 1) (m.x 7) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm173 (m : Model) : m.v 95 = F (m.x 1) (m.x 7) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm174 (m : Model) : m.v 103 = F (m.x 1) (m.x 7) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm175 (m : Model) : m.v 111 = F (m.x 1) (m.x 7) (m.x 5) := by
  change F (m.x 1) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm176 (m : Model) : m.v 119 = F (m.x 1) (m.x 7) (m.x 6) := by
  change F (m.x 1) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm201 (m : Model) : m.v 10 = F (m.x 2) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm203 (m : Model) : m.v 19 = F (m.x 2) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm204 (m : Model) : m.v 20 = F (m.x 2) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm205 (m : Model) : m.v 21 = F (m.x 2) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm206 (m : Model) : m.v 22 = F (m.x 2) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm207 (m : Model) : m.v 23 = F (m.x 2) (m.x 0) (m.x 7) := by
  change F (m.x 0) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm210 (m : Model) : m.v 10 = F (m.x 2) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 2) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm213 (m : Model) : m.v 83 = F (m.x 2) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm214 (m : Model) : m.v 84 = F (m.x 2) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm215 (m : Model) : m.v 85 = F (m.x 2) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm216 (m : Model) : m.v 86 = F (m.x 2) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm217 (m : Model) : m.v 87 = F (m.x 2) (m.x 1) (m.x 7) := by
  change F (m.x 1) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm230 (m : Model) : m.v 19 = F (m.x 2) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm231 (m : Model) : m.v 83 = F (m.x 2) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm234 (m : Model) : m.v 156 = F (m.x 2) (m.x 3) (m.x 4) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  rfl
theorem perm235 (m : Model) : m.v 157 = F (m.x 2) (m.x 3) (m.x 5) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  rfl
theorem perm236 (m : Model) : m.v 158 = F (m.x 2) (m.x 3) (m.x 6) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  rfl
theorem perm237 (m : Model) : m.v 159 = F (m.x 2) (m.x 3) (m.x 7) := by
  change F (m.x 2) (m.x 3) (m.x 7) = _
  rfl
theorem perm240 (m : Model) : m.v 20 = F (m.x 2) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm241 (m : Model) : m.v 84 = F (m.x 2) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm243 (m : Model) : m.v 156 = F (m.x 2) (m.x 4) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm245 (m : Model) : m.v 165 = F (m.x 2) (m.x 4) (m.x 5) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  rfl
theorem perm246 (m : Model) : m.v 166 = F (m.x 2) (m.x 4) (m.x 6) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  rfl
theorem perm247 (m : Model) : m.v 167 = F (m.x 2) (m.x 4) (m.x 7) := by
  change F (m.x 2) (m.x 4) (m.x 7) = _
  rfl
theorem perm250 (m : Model) : m.v 21 = F (m.x 2) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm251 (m : Model) : m.v 85 = F (m.x 2) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm253 (m : Model) : m.v 157 = F (m.x 2) (m.x 5) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm254 (m : Model) : m.v 165 = F (m.x 2) (m.x 5) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm256 (m : Model) : m.v 174 = F (m.x 2) (m.x 5) (m.x 6) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  rfl
theorem perm257 (m : Model) : m.v 175 = F (m.x 2) (m.x 5) (m.x 7) := by
  change F (m.x 2) (m.x 5) (m.x 7) = _
  rfl
theorem perm260 (m : Model) : m.v 22 = F (m.x 2) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm261 (m : Model) : m.v 86 = F (m.x 2) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm263 (m : Model) : m.v 158 = F (m.x 2) (m.x 6) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm264 (m : Model) : m.v 166 = F (m.x 2) (m.x 6) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm265 (m : Model) : m.v 174 = F (m.x 2) (m.x 6) (m.x 5) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm267 (m : Model) : m.v 183 = F (m.x 2) (m.x 6) (m.x 7) := by
  change F (m.x 2) (m.x 6) (m.x 7) = _
  rfl
theorem perm270 (m : Model) : m.v 23 = F (m.x 2) (m.x 7) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm271 (m : Model) : m.v 87 = F (m.x 2) (m.x 7) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm273 (m : Model) : m.v 159 = F (m.x 2) (m.x 7) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm274 (m : Model) : m.v 167 = F (m.x 2) (m.x 7) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm275 (m : Model) : m.v 175 = F (m.x 2) (m.x 7) (m.x 5) := by
  change F (m.x 2) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm276 (m : Model) : m.v 183 = F (m.x 2) (m.x 7) (m.x 6) := by
  change F (m.x 2) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm301 (m : Model) : m.v 11 = F (m.x 3) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm302 (m : Model) : m.v 19 = F (m.x 3) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm304 (m : Model) : m.v 28 = F (m.x 3) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm305 (m : Model) : m.v 29 = F (m.x 3) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm306 (m : Model) : m.v 30 = F (m.x 3) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm307 (m : Model) : m.v 31 = F (m.x 3) (m.x 0) (m.x 7) := by
  change F (m.x 0) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm310 (m : Model) : m.v 11 = F (m.x 3) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm312 (m : Model) : m.v 83 = F (m.x 3) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm314 (m : Model) : m.v 92 = F (m.x 3) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm315 (m : Model) : m.v 93 = F (m.x 3) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm316 (m : Model) : m.v 94 = F (m.x 3) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm317 (m : Model) : m.v 95 = F (m.x 3) (m.x 1) (m.x 7) := by
  change F (m.x 1) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm320 (m : Model) : m.v 19 = F (m.x 3) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm321 (m : Model) : m.v 83 = F (m.x 3) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 3) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm324 (m : Model) : m.v 156 = F (m.x 3) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm325 (m : Model) : m.v 157 = F (m.x 3) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm326 (m : Model) : m.v 158 = F (m.x 3) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm327 (m : Model) : m.v 159 = F (m.x 3) (m.x 2) (m.x 7) := by
  change F (m.x 2) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm340 (m : Model) : m.v 28 = F (m.x 3) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm341 (m : Model) : m.v 92 = F (m.x 3) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm342 (m : Model) : m.v 156 = F (m.x 3) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm345 (m : Model) : m.v 229 = F (m.x 3) (m.x 4) (m.x 5) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  rfl
theorem perm346 (m : Model) : m.v 230 = F (m.x 3) (m.x 4) (m.x 6) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  rfl
theorem perm347 (m : Model) : m.v 231 = F (m.x 3) (m.x 4) (m.x 7) := by
  change F (m.x 3) (m.x 4) (m.x 7) = _
  rfl
theorem perm350 (m : Model) : m.v 29 = F (m.x 3) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm351 (m : Model) : m.v 93 = F (m.x 3) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm352 (m : Model) : m.v 157 = F (m.x 3) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm354 (m : Model) : m.v 229 = F (m.x 3) (m.x 5) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm356 (m : Model) : m.v 238 = F (m.x 3) (m.x 5) (m.x 6) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  rfl
theorem perm357 (m : Model) : m.v 239 = F (m.x 3) (m.x 5) (m.x 7) := by
  change F (m.x 3) (m.x 5) (m.x 7) = _
  rfl
theorem perm360 (m : Model) : m.v 30 = F (m.x 3) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm361 (m : Model) : m.v 94 = F (m.x 3) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm362 (m : Model) : m.v 158 = F (m.x 3) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm364 (m : Model) : m.v 230 = F (m.x 3) (m.x 6) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm365 (m : Model) : m.v 238 = F (m.x 3) (m.x 6) (m.x 5) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm367 (m : Model) : m.v 247 = F (m.x 3) (m.x 6) (m.x 7) := by
  change F (m.x 3) (m.x 6) (m.x 7) = _
  rfl
theorem perm370 (m : Model) : m.v 31 = F (m.x 3) (m.x 7) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm371 (m : Model) : m.v 95 = F (m.x 3) (m.x 7) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm372 (m : Model) : m.v 159 = F (m.x 3) (m.x 7) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm374 (m : Model) : m.v 231 = F (m.x 3) (m.x 7) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm375 (m : Model) : m.v 239 = F (m.x 3) (m.x 7) (m.x 5) := by
  change F (m.x 3) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm376 (m : Model) : m.v 247 = F (m.x 3) (m.x 7) (m.x 6) := by
  change F (m.x 3) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm401 (m : Model) : m.v 12 = F (m.x 4) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm402 (m : Model) : m.v 20 = F (m.x 4) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm403 (m : Model) : m.v 28 = F (m.x 4) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm405 (m : Model) : m.v 37 = F (m.x 4) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm406 (m : Model) : m.v 38 = F (m.x 4) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm407 (m : Model) : m.v 39 = F (m.x 4) (m.x 0) (m.x 7) := by
  change F (m.x 0) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm410 (m : Model) : m.v 12 = F (m.x 4) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm412 (m : Model) : m.v 84 = F (m.x 4) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm413 (m : Model) : m.v 92 = F (m.x 4) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm415 (m : Model) : m.v 101 = F (m.x 4) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm416 (m : Model) : m.v 102 = F (m.x 4) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm417 (m : Model) : m.v 103 = F (m.x 4) (m.x 1) (m.x 7) := by
  change F (m.x 1) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm420 (m : Model) : m.v 20 = F (m.x 4) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm421 (m : Model) : m.v 84 = F (m.x 4) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm423 (m : Model) : m.v 156 = F (m.x 4) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm425 (m : Model) : m.v 165 = F (m.x 4) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm426 (m : Model) : m.v 166 = F (m.x 4) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm427 (m : Model) : m.v 167 = F (m.x 4) (m.x 2) (m.x 7) := by
  change F (m.x 2) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm430 (m : Model) : m.v 28 = F (m.x 4) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm431 (m : Model) : m.v 92 = F (m.x 4) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm432 (m : Model) : m.v 156 = F (m.x 4) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 4) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm435 (m : Model) : m.v 229 = F (m.x 4) (m.x 3) (m.x 5) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm436 (m : Model) : m.v 230 = F (m.x 4) (m.x 3) (m.x 6) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm437 (m : Model) : m.v 231 = F (m.x 4) (m.x 3) (m.x 7) := by
  change F (m.x 3) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm450 (m : Model) : m.v 37 = F (m.x 4) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm451 (m : Model) : m.v 101 = F (m.x 4) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm452 (m : Model) : m.v 165 = F (m.x 4) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm453 (m : Model) : m.v 229 = F (m.x 4) (m.x 5) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm456 (m : Model) : m.v 302 = F (m.x 4) (m.x 5) (m.x 6) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  rfl
theorem perm457 (m : Model) : m.v 303 = F (m.x 4) (m.x 5) (m.x 7) := by
  change F (m.x 4) (m.x 5) (m.x 7) = _
  rfl
theorem perm460 (m : Model) : m.v 38 = F (m.x 4) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm461 (m : Model) : m.v 102 = F (m.x 4) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm462 (m : Model) : m.v 166 = F (m.x 4) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm463 (m : Model) : m.v 230 = F (m.x 4) (m.x 6) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm465 (m : Model) : m.v 302 = F (m.x 4) (m.x 6) (m.x 5) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm467 (m : Model) : m.v 311 = F (m.x 4) (m.x 6) (m.x 7) := by
  change F (m.x 4) (m.x 6) (m.x 7) = _
  rfl
theorem perm470 (m : Model) : m.v 39 = F (m.x 4) (m.x 7) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm471 (m : Model) : m.v 103 = F (m.x 4) (m.x 7) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm472 (m : Model) : m.v 167 = F (m.x 4) (m.x 7) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm473 (m : Model) : m.v 231 = F (m.x 4) (m.x 7) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm475 (m : Model) : m.v 303 = F (m.x 4) (m.x 7) (m.x 5) := by
  change F (m.x 4) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm476 (m : Model) : m.v 311 = F (m.x 4) (m.x 7) (m.x 6) := by
  change F (m.x 4) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm501 (m : Model) : m.v 13 = F (m.x 5) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm502 (m : Model) : m.v 21 = F (m.x 5) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm503 (m : Model) : m.v 29 = F (m.x 5) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm504 (m : Model) : m.v 37 = F (m.x 5) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm506 (m : Model) : m.v 46 = F (m.x 5) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm507 (m : Model) : m.v 47 = F (m.x 5) (m.x 0) (m.x 7) := by
  change F (m.x 0) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm510 (m : Model) : m.v 13 = F (m.x 5) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm512 (m : Model) : m.v 85 = F (m.x 5) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm513 (m : Model) : m.v 93 = F (m.x 5) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm514 (m : Model) : m.v 101 = F (m.x 5) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm516 (m : Model) : m.v 110 = F (m.x 5) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm517 (m : Model) : m.v 111 = F (m.x 5) (m.x 1) (m.x 7) := by
  change F (m.x 1) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm520 (m : Model) : m.v 21 = F (m.x 5) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm521 (m : Model) : m.v 85 = F (m.x 5) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm523 (m : Model) : m.v 157 = F (m.x 5) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm524 (m : Model) : m.v 165 = F (m.x 5) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm526 (m : Model) : m.v 174 = F (m.x 5) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm527 (m : Model) : m.v 175 = F (m.x 5) (m.x 2) (m.x 7) := by
  change F (m.x 2) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm530 (m : Model) : m.v 29 = F (m.x 5) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm531 (m : Model) : m.v 93 = F (m.x 5) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm532 (m : Model) : m.v 157 = F (m.x 5) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm534 (m : Model) : m.v 229 = F (m.x 5) (m.x 3) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm536 (m : Model) : m.v 238 = F (m.x 5) (m.x 3) (m.x 6) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm537 (m : Model) : m.v 239 = F (m.x 5) (m.x 3) (m.x 7) := by
  change F (m.x 3) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm540 (m : Model) : m.v 37 = F (m.x 5) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm541 (m : Model) : m.v 101 = F (m.x 5) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm542 (m : Model) : m.v 165 = F (m.x 5) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm543 (m : Model) : m.v 229 = F (m.x 5) (m.x 4) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 5) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm546 (m : Model) : m.v 302 = F (m.x 5) (m.x 4) (m.x 6) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm547 (m : Model) : m.v 303 = F (m.x 5) (m.x 4) (m.x 7) := by
  change F (m.x 4) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm560 (m : Model) : m.v 46 = F (m.x 5) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm561 (m : Model) : m.v 110 = F (m.x 5) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm562 (m : Model) : m.v 174 = F (m.x 5) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm563 (m : Model) : m.v 238 = F (m.x 5) (m.x 6) (m.x 3) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm564 (m : Model) : m.v 302 = F (m.x 5) (m.x 6) (m.x 4) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm567 (m : Model) : m.v 375 = F (m.x 5) (m.x 6) (m.x 7) := by
  change F (m.x 5) (m.x 6) (m.x 7) = _
  rfl
theorem perm570 (m : Model) : m.v 47 = F (m.x 5) (m.x 7) (m.x 0) := by
  change F (m.x 0) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm571 (m : Model) : m.v 111 = F (m.x 5) (m.x 7) (m.x 1) := by
  change F (m.x 1) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm572 (m : Model) : m.v 175 = F (m.x 5) (m.x 7) (m.x 2) := by
  change F (m.x 2) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm573 (m : Model) : m.v 239 = F (m.x 5) (m.x 7) (m.x 3) := by
  change F (m.x 3) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm574 (m : Model) : m.v 303 = F (m.x 5) (m.x 7) (m.x 4) := by
  change F (m.x 4) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm576 (m : Model) : m.v 375 = F (m.x 5) (m.x 7) (m.x 6) := by
  change F (m.x 5) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm601 (m : Model) : m.v 14 = F (m.x 6) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm602 (m : Model) : m.v 22 = F (m.x 6) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm603 (m : Model) : m.v 30 = F (m.x 6) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm604 (m : Model) : m.v 38 = F (m.x 6) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm605 (m : Model) : m.v 46 = F (m.x 6) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm607 (m : Model) : m.v 55 = F (m.x 6) (m.x 0) (m.x 7) := by
  change F (m.x 0) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm610 (m : Model) : m.v 14 = F (m.x 6) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm612 (m : Model) : m.v 86 = F (m.x 6) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm613 (m : Model) : m.v 94 = F (m.x 6) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm614 (m : Model) : m.v 102 = F (m.x 6) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm615 (m : Model) : m.v 110 = F (m.x 6) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm617 (m : Model) : m.v 119 = F (m.x 6) (m.x 1) (m.x 7) := by
  change F (m.x 1) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm620 (m : Model) : m.v 22 = F (m.x 6) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm621 (m : Model) : m.v 86 = F (m.x 6) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm623 (m : Model) : m.v 158 = F (m.x 6) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm624 (m : Model) : m.v 166 = F (m.x 6) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm625 (m : Model) : m.v 174 = F (m.x 6) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm627 (m : Model) : m.v 183 = F (m.x 6) (m.x 2) (m.x 7) := by
  change F (m.x 2) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm630 (m : Model) : m.v 30 = F (m.x 6) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm631 (m : Model) : m.v 94 = F (m.x 6) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm632 (m : Model) : m.v 158 = F (m.x 6) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm634 (m : Model) : m.v 230 = F (m.x 6) (m.x 3) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm635 (m : Model) : m.v 238 = F (m.x 6) (m.x 3) (m.x 5) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm637 (m : Model) : m.v 247 = F (m.x 6) (m.x 3) (m.x 7) := by
  change F (m.x 3) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm640 (m : Model) : m.v 38 = F (m.x 6) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm641 (m : Model) : m.v 102 = F (m.x 6) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm642 (m : Model) : m.v 166 = F (m.x 6) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm643 (m : Model) : m.v 230 = F (m.x 6) (m.x 4) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm645 (m : Model) : m.v 302 = F (m.x 6) (m.x 4) (m.x 5) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm647 (m : Model) : m.v 311 = F (m.x 6) (m.x 4) (m.x 7) := by
  change F (m.x 4) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm650 (m : Model) : m.v 46 = F (m.x 6) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm651 (m : Model) : m.v 110 = F (m.x 6) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm652 (m : Model) : m.v 174 = F (m.x 6) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm653 (m : Model) : m.v 238 = F (m.x 6) (m.x 5) (m.x 3) := by
  change F (m.x 3) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm654 (m : Model) : m.v 302 = F (m.x 6) (m.x 5) (m.x 4) := by
  change F (m.x 4) (m.x 5) (m.x 6) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm657 (m : Model) : m.v 375 = F (m.x 6) (m.x 5) (m.x 7) := by
  change F (m.x 5) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm670 (m : Model) : m.v 55 = F (m.x 6) (m.x 7) (m.x 0) := by
  change F (m.x 0) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm671 (m : Model) : m.v 119 = F (m.x 6) (m.x 7) (m.x 1) := by
  change F (m.x 1) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm672 (m : Model) : m.v 183 = F (m.x 6) (m.x 7) (m.x 2) := by
  change F (m.x 2) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm673 (m : Model) : m.v 247 = F (m.x 6) (m.x 7) (m.x 3) := by
  change F (m.x 3) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm674 (m : Model) : m.v 311 = F (m.x 6) (m.x 7) (m.x 4) := by
  change F (m.x 4) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm675 (m : Model) : m.v 375 = F (m.x 6) (m.x 7) (m.x 5) := by
  change F (m.x 5) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm701 (m : Model) : m.v 15 = F (m.x 7) (m.x 0) (m.x 1) := by
  change F (m.x 0) (m.x 1) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm702 (m : Model) : m.v 23 = F (m.x 7) (m.x 0) (m.x 2) := by
  change F (m.x 0) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm703 (m : Model) : m.v 31 = F (m.x 7) (m.x 0) (m.x 3) := by
  change F (m.x 0) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm704 (m : Model) : m.v 39 = F (m.x 7) (m.x 0) (m.x 4) := by
  change F (m.x 0) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm705 (m : Model) : m.v 47 = F (m.x 7) (m.x 0) (m.x 5) := by
  change F (m.x 0) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm706 (m : Model) : m.v 55 = F (m.x 7) (m.x 0) (m.x 6) := by
  change F (m.x 0) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm710 (m : Model) : m.v 15 = F (m.x 7) (m.x 1) (m.x 0) := by
  change F (m.x 0) (m.x 1) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm712 (m : Model) : m.v 87 = F (m.x 7) (m.x 1) (m.x 2) := by
  change F (m.x 1) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm713 (m : Model) : m.v 95 = F (m.x 7) (m.x 1) (m.x 3) := by
  change F (m.x 1) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm714 (m : Model) : m.v 103 = F (m.x 7) (m.x 1) (m.x 4) := by
  change F (m.x 1) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm715 (m : Model) : m.v 111 = F (m.x 7) (m.x 1) (m.x 5) := by
  change F (m.x 1) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm716 (m : Model) : m.v 119 = F (m.x 7) (m.x 1) (m.x 6) := by
  change F (m.x 1) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm720 (m : Model) : m.v 23 = F (m.x 7) (m.x 2) (m.x 0) := by
  change F (m.x 0) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm721 (m : Model) : m.v 87 = F (m.x 7) (m.x 2) (m.x 1) := by
  change F (m.x 1) (m.x 2) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm723 (m : Model) : m.v 159 = F (m.x 7) (m.x 2) (m.x 3) := by
  change F (m.x 2) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm724 (m : Model) : m.v 167 = F (m.x 7) (m.x 2) (m.x 4) := by
  change F (m.x 2) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm725 (m : Model) : m.v 175 = F (m.x 7) (m.x 2) (m.x 5) := by
  change F (m.x 2) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm726 (m : Model) : m.v 183 = F (m.x 7) (m.x 2) (m.x 6) := by
  change F (m.x 2) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm730 (m : Model) : m.v 31 = F (m.x 7) (m.x 3) (m.x 0) := by
  change F (m.x 0) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm731 (m : Model) : m.v 95 = F (m.x 7) (m.x 3) (m.x 1) := by
  change F (m.x 1) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm732 (m : Model) : m.v 159 = F (m.x 7) (m.x 3) (m.x 2) := by
  change F (m.x 2) (m.x 3) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm734 (m : Model) : m.v 231 = F (m.x 7) (m.x 3) (m.x 4) := by
  change F (m.x 3) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm735 (m : Model) : m.v 239 = F (m.x 7) (m.x 3) (m.x 5) := by
  change F (m.x 3) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm736 (m : Model) : m.v 247 = F (m.x 7) (m.x 3) (m.x 6) := by
  change F (m.x 3) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm740 (m : Model) : m.v 39 = F (m.x 7) (m.x 4) (m.x 0) := by
  change F (m.x 0) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm741 (m : Model) : m.v 103 = F (m.x 7) (m.x 4) (m.x 1) := by
  change F (m.x 1) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm742 (m : Model) : m.v 167 = F (m.x 7) (m.x 4) (m.x 2) := by
  change F (m.x 2) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm743 (m : Model) : m.v 231 = F (m.x 7) (m.x 4) (m.x 3) := by
  change F (m.x 3) (m.x 4) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm745 (m : Model) : m.v 303 = F (m.x 7) (m.x 4) (m.x 5) := by
  change F (m.x 4) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm746 (m : Model) : m.v 311 = F (m.x 7) (m.x 4) (m.x 6) := by
  change F (m.x 4) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm750 (m : Model) : m.v 47 = F (m.x 7) (m.x 5) (m.x 0) := by
  change F (m.x 0) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm751 (m : Model) : m.v 111 = F (m.x 7) (m.x 5) (m.x 1) := by
  change F (m.x 1) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm752 (m : Model) : m.v 175 = F (m.x 7) (m.x 5) (m.x 2) := by
  change F (m.x 2) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm753 (m : Model) : m.v 239 = F (m.x 7) (m.x 5) (m.x 3) := by
  change F (m.x 3) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm754 (m : Model) : m.v 303 = F (m.x 7) (m.x 5) (m.x 4) := by
  change F (m.x 4) (m.x 5) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm756 (m : Model) : m.v 375 = F (m.x 7) (m.x 5) (m.x 6) := by
  change F (m.x 5) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm760 (m : Model) : m.v 55 = F (m.x 7) (m.x 6) (m.x 0) := by
  change F (m.x 0) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm761 (m : Model) : m.v 119 = F (m.x 7) (m.x 6) (m.x 1) := by
  change F (m.x 1) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm762 (m : Model) : m.v 183 = F (m.x 7) (m.x 6) (m.x 2) := by
  change F (m.x 2) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm763 (m : Model) : m.v 247 = F (m.x 7) (m.x 6) (m.x 3) := by
  change F (m.x 3) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm764 (m : Model) : m.v 311 = F (m.x 7) (m.x 6) (m.x 4) := by
  change F (m.x 4) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
theorem perm765 (m : Model) : m.v 375 = F (m.x 7) (m.x 6) (m.x 5) := by
  change F (m.x 5) (m.x 6) (m.x 7) = _
  simp only [F, mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]

end RectangularCircumradii.Signed.Eight
