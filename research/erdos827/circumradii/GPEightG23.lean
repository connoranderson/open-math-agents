import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c7976 (m : Model) : m.v 183 = m.v 239 → m.outer 1262 → m.v 29 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm726 m, perm735 m] at e
  rw [perm035 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7981 (m : Model) : m.v 183 = m.v 239 → ¬ m.outer 1262 → m.v 166 ≤ m.v 229 → False := by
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

theorem c7987 (m : Model) : m.v 166 = m.v 229 → m.v 183 = m.v 239 → False := by
  intro e e₂
  rw [perm426 m, perm435 m] at e
  rw [perm726 m, perm735 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8042 (m : Model) : m.v 23 = m.v 29 → m.outer 1263 → m.v 87 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm027 m, perm035 m] at e
  rw [perm127 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8047 (m : Model) : m.v 23 = m.v 29 → ¬ m.outer 1263 → m.v 238 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm027 m, perm035 m] at e
  rw [perm635 m, perm627 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8058 (m : Model) : m.v 167 = m.v 229 → m.outer 1263 → m.v 29 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm427 m, perm435 m] at e
  rw [perm035 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8060 (m : Model) : m.v 167 = m.v 229 → m.outer 1263 → m.v 93 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm427 m, perm435 m] at e
  rw [perm135 m, perm127 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8063 (m : Model) : m.v 167 = m.v 229 → ¬ m.outer 1263 → m.v 238 ≤ m.v 183 → False := by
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

theorem c8072 (m : Model) : m.v 23 = m.v 29 → m.v 87 = m.v 93 → False := by
  intro e e₂
  rw [perm027 m, perm035 m] at e
  rw [perm127 m, perm135 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8077 (m : Model) : m.v 167 = m.v 229 → m.v 183 = m.v 238 → False := by
  intro e e₂
  rw [perm427 m, perm435 m] at e
  rw [perm627 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8097 (m : Model) : m.v 157 = m.v 375 → m.v 156 ≤ m.v 311 → False := by
  intro e alt
  rw [perm523 m, perm567 m] at e
  rw [perm423 m, perm467 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c8107 (m : Model) : m.v 22 = m.v 31 → m.v 231 ≤ m.v 166 → False := by
  intro e alt
  rw [perm026 m, perm037 m] at e
  rw [perm437 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c8111 (m : Model) : m.v 86 = m.v 95 → m.v 22 ≤ m.v 31 → False := by
  intro e alt
  rw [perm126 m, perm137 m] at e
  rw [perm026 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c8112 (m : Model) : m.v 86 = m.v 95 → m.v 231 ≤ m.v 166 → False := by
  intro e alt
  rw [perm126 m, perm137 m] at e
  rw [perm437 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c8123 (m : Model) : m.v 174 = m.v 239 → m.v 166 ≤ m.v 231 → False := by
  intro e alt
  rw [perm526 m, perm537 m] at e
  rw [perm426 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c8125 (m : Model) : m.v 22 = m.v 31 → m.v 166 = m.v 231 → False := by
  intro e e₂
  rw [perm026 m, perm037 m] at e
  rw [perm426 m, perm437 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8127 (m : Model) : m.v 86 = m.v 95 → m.v 166 = m.v 231 → False := by
  intro e e₂
  rw [perm126 m, perm137 m] at e
  rw [perm426 m, perm437 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8148 (m : Model) : m.v 167 = m.v 230 → m.outer 1271 → m.v 30 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm427 m, perm436 m] at e
  rw [perm036 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8153 (m : Model) : m.v 167 = m.v 230 → ¬ m.outer 1271 → m.v 238 ≤ m.v 175 → False := by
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

theorem c8167 (m : Model) : m.v 167 = m.v 230 → m.v 175 = m.v 238 → False := by
  intro e e₂
  rw [perm427 m, perm436 m] at e
  rw [perm527 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8246 (m : Model) : m.v 183 = m.v 303 → m.outer 1326 → m.v 37 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm726 m, perm745 m] at e
  rw [perm045 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8251 (m : Model) : m.v 183 = m.v 303 → ¬ m.outer 1326 → m.v 158 ≤ m.v 229 → False := by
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

theorem c8254 (m : Model) : m.v 22 = m.v 37 → m.v 183 = m.v 303 → False := by
  intro e e₂
  rw [perm026 m, perm045 m] at e
  rw [perm726 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8257 (m : Model) : m.v 158 = m.v 229 → m.v 183 = m.v 303 → False := by
  intro e e₂
  rw [perm326 m, perm345 m] at e
  rw [perm726 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 7) (one_anchor (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8328 (m : Model) : m.v 159 = m.v 229 → m.outer 1327 → m.v 37 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm327 m, perm345 m] at e
  rw [perm045 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8329 (m : Model) : m.v 159 = m.v 229 → ¬ m.outer 1327 → m.v 23 ≤ m.v 37 → False := by
  intro e p alt
  rw [perm327 m, perm345 m] at e
  rw [perm027 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8330 (m : Model) : m.v 159 = m.v 229 → m.outer 1327 → m.v 101 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm327 m, perm345 m] at e
  rw [perm145 m, perm127 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8331 (m : Model) : m.v 159 = m.v 229 → ¬ m.outer 1327 → m.v 87 ≤ m.v 101 → False := by
  intro e p alt
  rw [perm327 m, perm345 m] at e
  rw [perm127 m, perm145 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8333 (m : Model) : m.v 159 = m.v 229 → ¬ m.outer 1327 → m.v 302 ≤ m.v 183 → False := by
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

theorem c8336 (m : Model) : m.v 183 = m.v 302 → m.outer 1327 → m.v 37 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm627 m, perm645 m] at e
  rw [perm045 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8341 (m : Model) : m.v 183 = m.v 302 → ¬ m.outer 1327 → m.v 159 ≤ m.v 229 → False := by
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

theorem c8347 (m : Model) : m.v 159 = m.v 229 → m.v 183 = m.v 302 → False := by
  intro e e₂
  rw [perm327 m, perm345 m] at e
  rw [perm627 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8381 (m : Model) : m.v 86 = m.v 103 → m.v 22 ≤ m.v 39 → False := by
  intro e alt
  rw [perm126 m, perm147 m] at e
  rw [perm026 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8382 (m : Model) : m.v 86 = m.v 103 → m.v 231 ≤ m.v 158 → False := by
  intro e alt
  rw [perm126 m, perm147 m] at e
  rw [perm347 m, perm326 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8426 (m : Model) : m.v 175 = m.v 302 → m.outer 1335 → m.v 38 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm527 m, perm546 m] at e
  rw [perm046 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8431 (m : Model) : m.v 175 = m.v 302 → ¬ m.outer 1335 → m.v 159 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm527 m, perm546 m] at e
  rw [perm327 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8434 (m : Model) : m.v 23 = m.v 38 → m.v 175 = m.v 302 → False := by
  intro e e₂
  rw [perm027 m, perm046 m] at e
  rw [perm527 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8437 (m : Model) : m.v 159 = m.v 230 → m.v 175 = m.v 302 → False := by
  intro e e₂
  rw [perm327 m, perm346 m] at e
  rw [perm527 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8450 (m : Model) : m.v 157 = m.v 247 → m.v 21 ≤ m.v 55 → False := by
  intro e alt
  rw [perm325 m, perm367 m] at e
  rw [perm025 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c8451 (m : Model) : m.v 157 = m.v 247 → m.v 85 ≤ m.v 119 → False := by
  intro e alt
  rw [perm325 m, perm367 m] at e
  rw [perm125 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c8476 (m : Model) : m.v 158 = m.v 239 → m.v 22 ≤ m.v 47 → False := by
  intro e alt
  rw [perm326 m, perm357 m] at e
  rw [perm026 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c8477 (m : Model) : m.v 158 = m.v 239 → m.v 86 ≤ m.v 111 → False := by
  intro e alt
  rw [perm326 m, perm357 m] at e
  rw [perm126 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c8516 (m : Model) : m.v 167 = m.v 302 → m.outer 1399 → m.v 46 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm427 m, perm456 m] at e
  rw [perm056 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8521 (m : Model) : m.v 167 = m.v 302 → ¬ m.outer 1399 → m.v 159 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm427 m, perm456 m] at e
  rw [perm327 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8527 (m : Model) : m.v 159 = m.v 238 → m.v 167 = m.v 302 → False := by
  intro e e₂
  rw [perm327 m, perm356 m] at e
  rw [perm427 m, perm456 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8535 (m : Model) : m.v 92 = m.v 110 → m.v 28 ≤ m.v 46 → False := by
  intro e alt
  rw [perm134 m, perm156 m] at e
  rw [perm034 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c8541 (m : Model) : m.v 156 = m.v 174 → m.v 92 ≤ m.v 110 → False := by
  intro e alt
  rw [perm234 m, perm256 m] at e
  rw [perm134 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c8556 (m : Model) : m.v 29 = m.v 38 → m.v 102 ≤ m.v 93 → False := by
  intro e alt
  rw [perm035 m, perm046 m] at e
  rw [perm146 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c8561 (m : Model) : m.v 93 = m.v 102 → m.v 29 ≤ m.v 38 → False := by
  intro e alt
  rw [perm135 m, perm146 m] at e
  rw [perm035 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c8562 (m : Model) : m.v 93 = m.v 102 → m.v 166 ≤ m.v 157 → False := by
  intro e alt
  rw [perm135 m, perm146 m] at e
  rw [perm246 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c8567 (m : Model) : m.v 157 = m.v 166 → m.v 93 ≤ m.v 102 → False := by
  intro e alt
  rw [perm235 m, perm246 m] at e
  rw [perm135 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c8590 (m : Model) : m.v 94 = m.v 101 → m.outer 1838 → m.v 37 ≤ m.v 30 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm045 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8593 (m : Model) : m.v 94 = m.v 101 → ¬ m.outer 1838 → m.v 165 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm245 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8595 (m : Model) : m.v 94 = m.v 101 → ¬ m.outer 1838 → m.v 303 ≤ m.v 247 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm745 m, perm736 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8612 (m : Model) : m.v 30 = m.v 37 → m.v 94 = m.v 101 → False := by
  intro e e₂
  rw [perm036 m, perm045 m] at e
  rw [perm136 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8615 (m : Model) : m.v 94 = m.v 101 → m.v 158 = m.v 165 → False := by
  intro e e₂
  rw [perm136 m, perm145 m] at e
  rw [perm236 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8617 (m : Model) : m.v 158 = m.v 165 → m.v 247 = m.v 303 → False := by
  intro e e₂
  rw [perm236 m, perm245 m] at e
  rw [perm736 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8625 (m : Model) : m.v 92 = m.v 111 → m.v 28 ≤ m.v 47 → False := by
  intro e alt
  rw [perm134 m, perm157 m] at e
  rw [perm034 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c8631 (m : Model) : m.v 156 = m.v 175 → m.v 92 ≤ m.v 111 → False := by
  intro e alt
  rw [perm234 m, perm257 m] at e
  rw [perm134 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c8651 (m : Model) : m.v 93 = m.v 103 → m.v 29 ≤ m.v 39 → False := by
  intro e alt
  rw [perm135 m, perm147 m] at e
  rw [perm035 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c8657 (m : Model) : m.v 157 = m.v 167 → m.v 93 ≤ m.v 103 → False := by
  intro e alt
  rw [perm235 m, perm247 m] at e
  rw [perm135 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c8664 (m : Model) : m.v 29 = m.v 39 → m.v 93 = m.v 103 → False := by
  intro e e₂
  rw [perm035 m, perm047 m] at e
  rw [perm135 m, perm147 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8674 (m : Model) : m.v 31 = m.v 37 → m.outer 1839 → m.v 159 ≤ m.v 165 → False := by
  intro e p alt
  rw [perm037 m, perm045 m] at e
  rw [perm237 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8677 (m : Model) : m.v 31 = m.v 37 → ¬ m.outer 1839 → m.v 302 ≤ m.v 247 → False := by
  intro e p alt
  rw [perm037 m, perm045 m] at e
  rw [perm645 m, perm637 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8680 (m : Model) : m.v 95 = m.v 101 → m.outer 1839 → m.v 37 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm137 m, perm145 m] at e
  rw [perm045 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8683 (m : Model) : m.v 95 = m.v 101 → ¬ m.outer 1839 → m.v 165 ≤ m.v 159 → False := by
  intro e p alt
  rw [perm137 m, perm145 m] at e
  rw [perm245 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8688 (m : Model) : m.v 159 = m.v 165 → m.outer 1839 → m.v 37 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm237 m, perm245 m] at e
  rw [perm045 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8693 (m : Model) : m.v 159 = m.v 165 → ¬ m.outer 1839 → m.v 302 ≤ m.v 247 → False := by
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

theorem c8702 (m : Model) : m.v 31 = m.v 37 → m.v 95 = m.v 101 → False := by
  intro e e₂
  rw [perm037 m, perm045 m] at e
  rw [perm137 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8703 (m : Model) : m.v 31 = m.v 37 → m.v 159 = m.v 165 → False := by
  intro e e₂
  rw [perm037 m, perm045 m] at e
  rw [perm237 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)


end RectangularCircumradii.Signed.GPEight
