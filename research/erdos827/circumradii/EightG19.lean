import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c6009 (m : Model) : m.v 175 = m.v 231 → m.outer 1253 → m.v 28 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm725 m, perm734 m] at e
  rw [perm034 m, perm025 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6011 (m : Model) : m.v 175 = m.v 231 → m.outer 1253 → m.v 92 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm725 m, perm734 m] at e
  rw [perm134 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6012 (m : Model) : m.v 175 = m.v 231 → ¬ m.outer 1253 → m.v 85 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm725 m, perm734 m] at e
  rw [perm125 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6014 (m : Model) : m.v 175 = m.v 231 → ¬ m.outer 1253 → m.v 174 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm725 m, perm734 m] at e
  rw [perm625 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6015 (m : Model) : m.v 21 = m.v 28 → m.v 85 = m.v 92 → False := by
  intro e e₂
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6017 (m : Model) : m.v 21 = m.v 28 → m.v 175 = m.v 231 → False := by
  intro e e₂
  rw [perm025 m, perm034 m] at e
  rw [perm725 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6018 (m : Model) : m.v 85 = m.v 92 → m.v 174 = m.v 230 → False := by
  intro e e₂
  rw [perm125 m, perm134 m] at e
  rw [perm625 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6019 (m : Model) : m.v 85 = m.v 92 → m.v 175 = m.v 231 → False := by
  intro e e₂
  rw [perm125 m, perm134 m] at e
  rw [perm725 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 7) (one_anchor (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6020 (m : Model) : m.v 174 = m.v 230 → m.v 175 = m.v 231 → False := by
  intro e e₂
  rw [perm625 m, perm634 m] at e
  rw [perm725 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6113 (m : Model) : m.v 19 = m.v 39 → m.v 103 ≤ m.v 83 → False := by
  intro e alt
  rw [perm023 m, perm047 m] at e
  rw [perm147 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6118 (m : Model) : m.v 83 = m.v 103 → m.v 19 ≤ m.v 39 → False := by
  intro e alt
  rw [perm123 m, perm147 m] at e
  rw [perm023 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6123 (m : Model) : m.v 157 = m.v 303 → m.v 19 ≤ m.v 39 → False := by
  intro e alt
  rw [perm523 m, perm547 m] at e
  rw [perm023 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6128 (m : Model) : m.v 158 = m.v 311 → m.v 19 ≤ m.v 39 → False := by
  intro e alt
  rw [perm623 m, perm647 m] at e
  rw [perm023 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6130 (m : Model) : m.v 158 = m.v 311 → m.v 157 ≤ m.v 303 → False := by
  intro e alt
  rw [perm623 m, perm647 m] at e
  rw [perm523 m, perm547 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6139 (m : Model) : m.v 20 = m.v 31 → m.v 95 ≤ m.v 84 → False := by
  intro e alt
  rw [perm024 m, perm037 m] at e
  rw [perm137 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6144 (m : Model) : m.v 84 = m.v 95 → m.v 20 ≤ m.v 31 → False := by
  intro e alt
  rw [perm124 m, perm137 m] at e
  rw [perm024 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6149 (m : Model) : m.v 165 = m.v 239 → m.v 20 ≤ m.v 31 → False := by
  intro e alt
  rw [perm524 m, perm537 m] at e
  rw [perm024 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6154 (m : Model) : m.v 166 = m.v 247 → m.v 20 ≤ m.v 31 → False := by
  intro e alt
  rw [perm624 m, perm637 m] at e
  rw [perm024 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6156 (m : Model) : m.v 166 = m.v 247 → m.v 165 ≤ m.v 239 → False := by
  intro e alt
  rw [perm624 m, perm637 m] at e
  rw [perm524 m, perm537 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6165 (m : Model) : m.v 23 = m.v 28 → m.outer 1255 → m.v 87 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm027 m, perm034 m] at e
  rw [perm127 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6168 (m : Model) : m.v 23 = m.v 28 → ¬ m.outer 1255 → m.v 229 ≤ m.v 175 → False := by
  intro e p alt
  rw [perm027 m, perm034 m] at e
  rw [perm534 m, perm527 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6181 (m : Model) : m.v 175 = m.v 229 → m.outer 1255 → m.v 28 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm527 m, perm534 m] at e
  rw [perm034 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6186 (m : Model) : m.v 175 = m.v 229 → ¬ m.outer 1255 → m.v 230 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm527 m, perm534 m] at e
  rw [perm634 m, perm627 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6200 (m : Model) : m.v 175 = m.v 229 → m.v 183 = m.v 230 → False := by
  intro e e₂
  rw [perm527 m, perm534 m] at e
  rw [perm627 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6265 (m : Model) : m.v 86 = m.v 93 → m.outer 1262 → m.v 166 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm126 m, perm135 m] at e
  rw [perm426 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6266 (m : Model) : m.v 86 = m.v 93 → ¬ m.outer 1262 → m.v 229 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm126 m, perm135 m] at e
  rw [perm435 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6268 (m : Model) : m.v 86 = m.v 93 → ¬ m.outer 1262 → m.v 239 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm126 m, perm135 m] at e
  rw [perm735 m, perm726 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6279 (m : Model) : m.v 183 = m.v 239 → m.outer 1262 → m.v 29 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm726 m, perm735 m] at e
  rw [perm035 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6283 (m : Model) : m.v 183 = m.v 239 → m.outer 1262 → m.v 229 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm726 m, perm735 m] at e
  rw [perm435 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6284 (m : Model) : m.v 183 = m.v 239 → ¬ m.outer 1262 → m.v 166 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm726 m, perm735 m] at e
  rw [perm426 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6289 (m : Model) : m.v 86 = m.v 93 → m.v 183 = m.v 239 → False := by
  intro e e₂
  rw [perm126 m, perm135 m] at e
  rw [perm726 m, perm735 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 7) (one_anchor (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6290 (m : Model) : m.v 166 = m.v 229 → m.v 183 = m.v 239 → False := by
  intro e e₂
  rw [perm426 m, perm435 m] at e
  rw [perm726 m, perm735 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6293 (m : Model) : m.v 19 = m.v 47 → m.v 111 ≤ m.v 83 → False := by
  intro e alt
  rw [perm023 m, perm057 m] at e
  rw [perm157 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c6298 (m : Model) : m.v 83 = m.v 111 → m.v 19 ≤ m.v 47 → False := by
  intro e alt
  rw [perm123 m, perm157 m] at e
  rw [perm023 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c6303 (m : Model) : m.v 156 = m.v 303 → m.v 19 ≤ m.v 47 → False := by
  intro e alt
  rw [perm423 m, perm457 m] at e
  rw [perm023 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c6304 (m : Model) : m.v 156 = m.v 303 → m.v 83 ≤ m.v 111 → False := by
  intro e alt
  rw [perm423 m, perm457 m] at e
  rw [perm123 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c6308 (m : Model) : m.v 158 = m.v 375 → m.v 19 ≤ m.v 47 → False := by
  intro e alt
  rw [perm623 m, perm657 m] at e
  rw [perm023 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c6319 (m : Model) : m.v 21 = m.v 31 → m.v 95 ≤ m.v 85 → False := by
  intro e alt
  rw [perm025 m, perm037 m] at e
  rw [perm137 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c6329 (m : Model) : m.v 165 = m.v 231 → m.v 21 ≤ m.v 31 → False := by
  intro e alt
  rw [perm425 m, perm437 m] at e
  rw [perm025 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c6334 (m : Model) : m.v 174 = m.v 247 → m.v 21 ≤ m.v 31 → False := by
  intro e alt
  rw [perm625 m, perm637 m] at e
  rw [perm025 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c6340 (m : Model) : m.v 85 = m.v 95 → m.v 165 = m.v 231 → False := by
  intro e e₂
  rw [perm125 m, perm137 m] at e
  rw [perm425 m, perm437 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6345 (m : Model) : m.v 23 = m.v 29 → m.outer 1263 → m.v 87 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm027 m, perm035 m] at e
  rw [perm127 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6348 (m : Model) : m.v 23 = m.v 29 → ¬ m.outer 1263 → m.v 229 ≤ m.v 167 → False := by
  intro e p alt
  rw [perm027 m, perm035 m] at e
  rw [perm435 m, perm427 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6353 (m : Model) : m.v 87 = m.v 93 → m.outer 1263 → m.v 29 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm127 m, perm135 m] at e
  rw [perm035 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6358 (m : Model) : m.v 87 = m.v 93 → ¬ m.outer 1263 → m.v 238 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm127 m, perm135 m] at e
  rw [perm635 m, perm627 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6361 (m : Model) : m.v 167 = m.v 229 → m.outer 1263 → m.v 29 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm427 m, perm435 m] at e
  rw [perm035 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6366 (m : Model) : m.v 167 = m.v 229 → ¬ m.outer 1263 → m.v 238 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm427 m, perm435 m] at e
  rw [perm635 m, perm627 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6375 (m : Model) : m.v 23 = m.v 29 → m.v 87 = m.v 93 → False := by
  intro e e₂
  rw [perm027 m, perm035 m] at e
  rw [perm127 m, perm135 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6376 (m : Model) : m.v 23 = m.v 29 → m.v 167 = m.v 229 → False := by
  intro e e₂
  rw [perm027 m, perm035 m] at e
  rw [perm427 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6380 (m : Model) : m.v 167 = m.v 229 → m.v 183 = m.v 238 → False := by
  intro e e₂
  rw [perm427 m, perm435 m] at e
  rw [perm627 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6393 (m : Model) : m.v 156 = m.v 311 → m.v 19 ≤ m.v 55 → False := by
  intro e alt
  rw [perm423 m, perm467 m] at e
  rw [perm023 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c6394 (m : Model) : m.v 156 = m.v 311 → m.v 83 ≤ m.v 119 → False := by
  intro e alt
  rw [perm423 m, perm467 m] at e
  rw [perm123 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c6395 (m : Model) : m.v 156 = m.v 311 → m.v 375 ≤ m.v 157 → False := by
  intro e alt
  rw [perm423 m, perm467 m] at e
  rw [perm567 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c6398 (m : Model) : m.v 157 = m.v 375 → m.v 19 ≤ m.v 55 → False := by
  intro e alt
  rw [perm523 m, perm567 m] at e
  rw [perm023 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c6419 (m : Model) : m.v 166 = m.v 231 → m.v 22 ≤ m.v 31 → False := by
  intro e alt
  rw [perm426 m, perm437 m] at e
  rw [perm026 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c6424 (m : Model) : m.v 174 = m.v 239 → m.v 22 ≤ m.v 31 → False := by
  intro e alt
  rw [perm526 m, perm537 m] at e
  rw [perm026 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c6451 (m : Model) : m.v 167 = m.v 230 → m.outer 1271 → m.v 30 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm427 m, perm436 m] at e
  rw [perm036 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6456 (m : Model) : m.v 167 = m.v 230 → ¬ m.outer 1271 → m.v 238 ≤ m.v 175 → False := by
  intro e p alt
  rw [perm427 m, perm436 m] at e
  rw [perm536 m, perm527 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6468 (m : Model) : m.v 87 = m.v 94 → m.v 167 = m.v 230 → False := by
  intro e e₂
  rw [perm127 m, perm136 m] at e
  rw [perm427 m, perm436 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6469 (m : Model) : m.v 87 = m.v 94 → m.v 175 = m.v 238 → False := by
  intro e e₂
  rw [perm127 m, perm136 m] at e
  rw [perm527 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6470 (m : Model) : m.v 167 = m.v 230 → m.v 175 = m.v 238 → False := by
  intro e e₂
  rw [perm427 m, perm436 m] at e
  rw [perm527 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6489 (m : Model) : m.v 167 = m.v 375 → m.v 84 ≤ m.v 110 → False := by
  intro e alt
  rw [perm724 m, perm756 m] at e
  rw [perm124 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6515 (m : Model) : m.v 175 = m.v 311 → m.v 85 ≤ m.v 102 → False := by
  intro e alt
  rw [perm725 m, perm746 m] at e
  rw [perm125 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6549 (m : Model) : m.v 183 = m.v 303 → m.outer 1326 → m.v 37 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm726 m, perm745 m] at e
  rw [perm045 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6554 (m : Model) : m.v 183 = m.v 303 → ¬ m.outer 1326 → m.v 158 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm726 m, perm745 m] at e
  rw [perm326 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6563 (m : Model) : m.v 20 = m.v 47 → m.v 111 ≤ m.v 84 → False := by
  intro e alt
  rw [perm024 m, perm057 m] at e
  rw [perm157 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6564 (m : Model) : m.v 20 = m.v 47 → m.v 239 ≤ m.v 156 → False := by
  intro e alt
  rw [perm024 m, perm057 m] at e
  rw [perm357 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6568 (m : Model) : m.v 84 = m.v 111 → m.v 20 ≤ m.v 47 → False := by
  intro e alt
  rw [perm124 m, perm157 m] at e
  rw [perm024 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6573 (m : Model) : m.v 156 = m.v 239 → m.v 20 ≤ m.v 47 → False := by
  intro e alt
  rw [perm324 m, perm357 m] at e
  rw [perm024 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6574 (m : Model) : m.v 156 = m.v 239 → m.v 84 ≤ m.v 111 → False := by
  intro e alt
  rw [perm324 m, perm357 m] at e
  rw [perm124 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt


end RectangularCircumradii.Signed.Eight
