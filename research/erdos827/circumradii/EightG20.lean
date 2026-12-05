import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c6579 (m : Model) : m.v 166 = m.v 375 → m.v 84 ≤ m.v 111 → False := by
  intro e alt
  rw [perm624 m, perm657 m] at e
  rw [perm124 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6589 (m : Model) : m.v 21 = m.v 39 → m.v 103 ≤ m.v 85 → False := by
  intro e alt
  rw [perm025 m, perm047 m] at e
  rw [perm147 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6590 (m : Model) : m.v 21 = m.v 39 → m.v 231 ≤ m.v 157 → False := by
  intro e alt
  rw [perm025 m, perm047 m] at e
  rw [perm347 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6595 (m : Model) : m.v 85 = m.v 103 → m.v 231 ≤ m.v 157 → False := by
  intro e alt
  rw [perm125 m, perm147 m] at e
  rw [perm347 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6599 (m : Model) : m.v 157 = m.v 231 → m.v 21 ≤ m.v 39 → False := by
  intro e alt
  rw [perm325 m, perm347 m] at e
  rw [perm025 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6600 (m : Model) : m.v 157 = m.v 231 → m.v 85 ≤ m.v 103 → False := by
  intro e alt
  rw [perm325 m, perm347 m] at e
  rw [perm125 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6605 (m : Model) : m.v 174 = m.v 311 → m.v 85 ≤ m.v 103 → False := by
  intro e alt
  rw [perm625 m, perm647 m] at e
  rw [perm125 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6610 (m : Model) : m.v 85 = m.v 103 → m.v 157 = m.v 231 → False := by
  intro e e₂
  rw [perm125 m, perm147 m] at e
  rw [perm325 m, perm347 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6623 (m : Model) : m.v 87 = m.v 101 → m.outer 1327 → m.v 37 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm127 m, perm145 m] at e
  rw [perm045 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6625 (m : Model) : m.v 87 = m.v 101 → m.outer 1327 → m.v 159 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm127 m, perm145 m] at e
  rw [perm327 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6626 (m : Model) : m.v 87 = m.v 101 → ¬ m.outer 1327 → m.v 229 ≤ m.v 159 → False := by
  intro e p alt
  rw [perm127 m, perm145 m] at e
  rw [perm345 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6628 (m : Model) : m.v 87 = m.v 101 → ¬ m.outer 1327 → m.v 302 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm127 m, perm145 m] at e
  rw [perm645 m, perm627 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6631 (m : Model) : m.v 159 = m.v 229 → m.outer 1327 → m.v 37 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm327 m, perm345 m] at e
  rw [perm045 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6636 (m : Model) : m.v 159 = m.v 229 → ¬ m.outer 1327 → m.v 302 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm327 m, perm345 m] at e
  rw [perm645 m, perm627 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6639 (m : Model) : m.v 183 = m.v 302 → m.outer 1327 → m.v 37 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm627 m, perm645 m] at e
  rw [perm045 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6644 (m : Model) : m.v 183 = m.v 302 → ¬ m.outer 1327 → m.v 159 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm627 m, perm645 m] at e
  rw [perm327 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6648 (m : Model) : m.v 87 = m.v 101 → m.v 159 = m.v 229 → False := by
  intro e e₂
  rw [perm127 m, perm145 m] at e
  rw [perm327 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6649 (m : Model) : m.v 87 = m.v 101 → m.v 183 = m.v 302 → False := by
  intro e e₂
  rw [perm127 m, perm145 m] at e
  rw [perm627 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6650 (m : Model) : m.v 159 = m.v 229 → m.v 183 = m.v 302 → False := by
  intro e e₂
  rw [perm327 m, perm345 m] at e
  rw [perm627 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6663 (m : Model) : m.v 156 = m.v 247 → m.v 20 ≤ m.v 55 → False := by
  intro e alt
  rw [perm324 m, perm367 m] at e
  rw [perm024 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c6665 (m : Model) : m.v 156 = m.v 247 → m.v 375 ≤ m.v 165 → False := by
  intro e alt
  rw [perm324 m, perm367 m] at e
  rw [perm567 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c6669 (m : Model) : m.v 165 = m.v 375 → m.v 84 ≤ m.v 119 → False := by
  intro e alt
  rw [perm524 m, perm567 m] at e
  rw [perm124 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c6689 (m : Model) : m.v 158 = m.v 231 → m.v 22 ≤ m.v 39 → False := by
  intro e alt
  rw [perm326 m, perm347 m] at e
  rw [perm026 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c6695 (m : Model) : m.v 174 = m.v 303 → m.v 86 ≤ m.v 103 → False := by
  intro e alt
  rw [perm526 m, perm547 m] at e
  rw [perm126 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c6715 (m : Model) : m.v 87 = m.v 102 → m.outer 1335 → m.v 159 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm127 m, perm146 m] at e
  rw [perm327 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6718 (m : Model) : m.v 87 = m.v 102 → ¬ m.outer 1335 → m.v 302 ≤ m.v 175 → False := by
  intro e p alt
  rw [perm127 m, perm146 m] at e
  rw [perm546 m, perm527 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6724 (m : Model) : m.v 159 = m.v 230 → ¬ m.outer 1335 → m.v 87 ≤ m.v 102 → False := by
  intro e p alt
  rw [perm327 m, perm346 m] at e
  rw [perm127 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6725 (m : Model) : m.v 159 = m.v 230 → m.outer 1335 → m.v 175 ≤ m.v 302 → False := by
  intro e p alt
  rw [perm327 m, perm346 m] at e
  rw [perm527 m, perm546 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6738 (m : Model) : m.v 87 = m.v 102 → m.v 159 = m.v 230 → False := by
  intro e e₂
  rw [perm127 m, perm146 m] at e
  rw [perm327 m, perm346 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6748 (m : Model) : m.v 85 = m.v 119 → m.v 21 ≤ m.v 55 → False := by
  intro e alt
  rw [perm125 m, perm167 m] at e
  rw [perm025 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c6753 (m : Model) : m.v 157 = m.v 247 → m.v 21 ≤ m.v 55 → False := by
  intro e alt
  rw [perm325 m, perm367 m] at e
  rw [perm025 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c6759 (m : Model) : m.v 165 = m.v 311 → m.v 85 ≤ m.v 119 → False := by
  intro e alt
  rw [perm425 m, perm467 m] at e
  rw [perm125 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c6760 (m : Model) : m.v 165 = m.v 311 → m.v 157 ≤ m.v 247 → False := by
  intro e alt
  rw [perm425 m, perm467 m] at e
  rw [perm325 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c6774 (m : Model) : m.v 86 = m.v 111 → m.v 22 ≤ m.v 47 → False := by
  intro e alt
  rw [perm126 m, perm157 m] at e
  rw [perm026 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c6779 (m : Model) : m.v 158 = m.v 239 → m.v 22 ≤ m.v 47 → False := by
  intro e alt
  rw [perm326 m, perm357 m] at e
  rw [perm026 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c6785 (m : Model) : m.v 166 = m.v 303 → m.v 86 ≤ m.v 111 → False := by
  intro e alt
  rw [perm426 m, perm457 m] at e
  rw [perm126 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c6786 (m : Model) : m.v 166 = m.v 303 → m.v 158 ≤ m.v 239 → False := by
  intro e alt
  rw [perm426 m, perm457 m] at e
  rw [perm326 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c6915 (m : Model) : m.v 30 = m.v 37 → m.v 94 = m.v 101 → False := by
  intro e e₂
  rw [perm036 m, perm045 m] at e
  rw [perm136 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6920 (m : Model) : m.v 158 = m.v 165 → m.v 247 = m.v 303 → False := by
  intro e e₂
  rw [perm236 m, perm245 m] at e
  rw [perm736 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6923 (m : Model) : m.v 28 = m.v 47 → m.v 111 ≤ m.v 92 → False := by
  intro e alt
  rw [perm034 m, perm057 m] at e
  rw [perm157 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6924 (m : Model) : m.v 28 = m.v 47 → m.v 175 ≤ m.v 156 → False := by
  intro e alt
  rw [perm034 m, perm057 m] at e
  rw [perm257 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6928 (m : Model) : m.v 92 = m.v 111 → m.v 28 ≤ m.v 47 → False := by
  intro e alt
  rw [perm134 m, perm157 m] at e
  rw [perm034 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6929 (m : Model) : m.v 92 = m.v 111 → m.v 175 ≤ m.v 156 → False := by
  intro e alt
  rw [perm134 m, perm157 m] at e
  rw [perm257 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6933 (m : Model) : m.v 156 = m.v 175 → m.v 28 ≤ m.v 47 → False := by
  intro e alt
  rw [perm234 m, perm257 m] at e
  rw [perm034 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6934 (m : Model) : m.v 156 = m.v 175 → m.v 92 ≤ m.v 111 → False := by
  intro e alt
  rw [perm234 m, perm257 m] at e
  rw [perm134 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c6949 (m : Model) : m.v 29 = m.v 39 → m.v 103 ≤ m.v 93 → False := by
  intro e alt
  rw [perm035 m, perm047 m] at e
  rw [perm147 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6950 (m : Model) : m.v 29 = m.v 39 → m.v 167 ≤ m.v 157 → False := by
  intro e alt
  rw [perm035 m, perm047 m] at e
  rw [perm247 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6955 (m : Model) : m.v 93 = m.v 103 → m.v 167 ≤ m.v 157 → False := by
  intro e alt
  rw [perm135 m, perm147 m] at e
  rw [perm247 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6959 (m : Model) : m.v 157 = m.v 167 → m.v 29 ≤ m.v 39 → False := by
  intro e alt
  rw [perm235 m, perm247 m] at e
  rw [perm035 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6960 (m : Model) : m.v 157 = m.v 167 → m.v 93 ≤ m.v 103 → False := by
  intro e alt
  rw [perm235 m, perm247 m] at e
  rw [perm135 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c6967 (m : Model) : m.v 29 = m.v 39 → m.v 93 = m.v 103 → False := by
  intro e e₂
  rw [perm035 m, perm047 m] at e
  rw [perm135 m, perm147 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6968 (m : Model) : m.v 29 = m.v 39 → m.v 157 = m.v 167 → False := by
  intro e e₂
  rw [perm035 m, perm047 m] at e
  rw [perm235 m, perm247 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6991 (m : Model) : m.v 159 = m.v 165 → m.outer 1839 → m.v 37 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm237 m, perm245 m] at e
  rw [perm045 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6993 (m : Model) : m.v 159 = m.v 165 → m.outer 1839 → m.v 101 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm237 m, perm245 m] at e
  rw [perm145 m, perm137 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6996 (m : Model) : m.v 159 = m.v 165 → ¬ m.outer 1839 → m.v 302 ≤ m.v 247 → False := by
  intro e p alt
  rw [perm237 m, perm245 m] at e
  rw [perm645 m, perm637 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7005 (m : Model) : m.v 31 = m.v 37 → m.v 95 = m.v 101 → False := by
  intro e e₂
  rw [perm037 m, perm045 m] at e
  rw [perm137 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7006 (m : Model) : m.v 31 = m.v 37 → m.v 159 = m.v 165 → False := by
  intro e e₂
  rw [perm037 m, perm045 m] at e
  rw [perm237 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7008 (m : Model) : m.v 95 = m.v 101 → m.v 159 = m.v 165 → False := by
  intro e e₂
  rw [perm137 m, perm145 m] at e
  rw [perm237 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7023 (m : Model) : m.v 156 = m.v 183 → m.v 28 ≤ m.v 55 → False := by
  intro e alt
  rw [perm234 m, perm267 m] at e
  rw [perm034 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c7024 (m : Model) : m.v 156 = m.v 183 → m.v 92 ≤ m.v 119 → False := by
  intro e alt
  rw [perm234 m, perm267 m] at e
  rw [perm134 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c7049 (m : Model) : m.v 158 = m.v 167 → m.v 30 ≤ m.v 39 → False := by
  intro e alt
  rw [perm236 m, perm247 m] at e
  rw [perm036 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c7098 (m : Model) : m.v 95 = m.v 102 → m.v 159 = m.v 166 → False := by
  intro e e₂
  rw [perm137 m, perm146 m] at e
  rw [perm237 m, perm246 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7100 (m : Model) : m.v 159 = m.v 166 → m.v 239 = m.v 302 → False := by
  intro e e₂
  rw [perm237 m, perm246 m] at e
  rw [perm537 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7108 (m : Model) : m.v 93 = m.v 119 → m.v 29 ≤ m.v 55 → False := by
  intro e alt
  rw [perm135 m, perm167 m] at e
  rw [perm035 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c7113 (m : Model) : m.v 157 = m.v 183 → m.v 29 ≤ m.v 55 → False := by
  intro e alt
  rw [perm235 m, perm267 m] at e
  rw [perm035 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c7120 (m : Model) : m.v 229 = m.v 311 → m.v 157 ≤ m.v 183 → False := by
  intro e alt
  rw [perm435 m, perm467 m] at e
  rw [perm235 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c7134 (m : Model) : m.v 94 = m.v 111 → m.v 30 ≤ m.v 47 → False := by
  intro e alt
  rw [perm136 m, perm157 m] at e
  rw [perm036 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c7139 (m : Model) : m.v 158 = m.v 175 → m.v 30 ≤ m.v 47 → False := by
  intro e alt
  rw [perm236 m, perm257 m] at e
  rw [perm036 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c7146 (m : Model) : m.v 230 = m.v 303 → m.v 158 ≤ m.v 175 → False := by
  intro e alt
  rw [perm436 m, perm457 m] at e
  rw [perm236 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c7164 (m : Model) : m.v 95 = m.v 110 → ¬ m.outer 1911 → m.v 31 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm137 m, perm156 m] at e
  rw [perm037 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt


end RectangularCircumradii.Signed.Eight
