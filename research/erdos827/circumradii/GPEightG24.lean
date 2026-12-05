import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c8704 (m : Model) : m.v 31 = m.v 37 → m.v 247 = m.v 302 → False := by
  intro e e₂
  rw [perm037 m, perm045 m] at e
  rw [perm637 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8705 (m : Model) : m.v 95 = m.v 101 → m.v 159 = m.v 165 → False := by
  intro e e₂
  rw [perm137 m, perm145 m] at e
  rw [perm237 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8707 (m : Model) : m.v 159 = m.v 165 → m.v 247 = m.v 302 → False := by
  intro e e₂
  rw [perm237 m, perm245 m] at e
  rw [perm637 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8710 (m : Model) : m.v 28 = m.v 55 → m.v 119 ≤ m.v 92 → False := by
  intro e alt
  rw [perm034 m, perm067 m] at e
  rw [perm167 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c8715 (m : Model) : m.v 92 = m.v 119 → m.v 28 ≤ m.v 55 → False := by
  intro e alt
  rw [perm134 m, perm167 m] at e
  rw [perm034 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c8721 (m : Model) : m.v 156 = m.v 183 → m.v 92 ≤ m.v 119 → False := by
  intro e alt
  rw [perm234 m, perm267 m] at e
  rw [perm134 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c8737 (m : Model) : m.v 30 = m.v 39 → m.v 167 ≤ m.v 158 → False := by
  intro e alt
  rw [perm036 m, perm047 m] at e
  rw [perm247 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8741 (m : Model) : m.v 94 = m.v 103 → m.v 30 ≤ m.v 39 → False := by
  intro e alt
  rw [perm136 m, perm147 m] at e
  rw [perm036 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8742 (m : Model) : m.v 94 = m.v 103 → m.v 167 ≤ m.v 158 → False := by
  intro e alt
  rw [perm136 m, perm147 m] at e
  rw [perm247 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8746 (m : Model) : m.v 158 = m.v 167 → m.v 30 ≤ m.v 39 → False := by
  intro e alt
  rw [perm236 m, perm247 m] at e
  rw [perm036 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8747 (m : Model) : m.v 158 = m.v 167 → m.v 94 ≤ m.v 103 → False := by
  intro e alt
  rw [perm236 m, perm247 m] at e
  rw [perm136 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c8754 (m : Model) : m.v 30 = m.v 39 → m.v 94 = m.v 103 → False := by
  intro e e₂
  rw [perm036 m, perm047 m] at e
  rw [perm136 m, perm147 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8755 (m : Model) : m.v 30 = m.v 39 → m.v 158 = m.v 167 → False := by
  intro e e₂
  rw [perm036 m, perm047 m] at e
  rw [perm236 m, perm247 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8757 (m : Model) : m.v 94 = m.v 103 → m.v 158 = m.v 167 → False := by
  intro e e₂
  rw [perm136 m, perm147 m] at e
  rw [perm236 m, perm247 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8764 (m : Model) : m.v 31 = m.v 38 → m.outer 1847 → m.v 159 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm037 m, perm046 m] at e
  rw [perm237 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8767 (m : Model) : m.v 31 = m.v 38 → ¬ m.outer 1847 → m.v 302 ≤ m.v 239 → False := by
  intro e p alt
  rw [perm037 m, perm046 m] at e
  rw [perm546 m, perm537 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8778 (m : Model) : m.v 159 = m.v 166 → m.outer 1847 → m.v 38 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm237 m, perm246 m] at e
  rw [perm046 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8781 (m : Model) : m.v 159 = m.v 166 → ¬ m.outer 1847 → m.v 95 ≤ m.v 102 → False := by
  intro e p alt
  rw [perm237 m, perm246 m] at e
  rw [perm137 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8792 (m : Model) : m.v 31 = m.v 38 → m.v 95 = m.v 102 → False := by
  intro e e₂
  rw [perm037 m, perm046 m] at e
  rw [perm137 m, perm146 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8793 (m : Model) : m.v 31 = m.v 38 → m.v 159 = m.v 166 → False := by
  intro e e₂
  rw [perm037 m, perm046 m] at e
  rw [perm237 m, perm246 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8794 (m : Model) : m.v 31 = m.v 38 → m.v 239 = m.v 302 → False := by
  intro e e₂
  rw [perm037 m, perm046 m] at e
  rw [perm537 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8797 (m : Model) : m.v 159 = m.v 166 → m.v 239 = m.v 302 → False := by
  intro e e₂
  rw [perm237 m, perm246 m] at e
  rw [perm537 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8805 (m : Model) : m.v 93 = m.v 119 → m.v 29 ≤ m.v 55 → False := by
  intro e alt
  rw [perm135 m, perm167 m] at e
  rw [perm035 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c8810 (m : Model) : m.v 157 = m.v 183 → m.v 29 ≤ m.v 55 → False := by
  intro e alt
  rw [perm235 m, perm267 m] at e
  rw [perm035 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c8831 (m : Model) : m.v 94 = m.v 111 → m.v 30 ≤ m.v 47 → False := by
  intro e alt
  rw [perm136 m, perm157 m] at e
  rw [perm036 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c8836 (m : Model) : m.v 158 = m.v 175 → m.v 30 ≤ m.v 47 → False := by
  intro e alt
  rw [perm236 m, perm257 m] at e
  rw [perm036 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c8837 (m : Model) : m.v 158 = m.v 175 → m.v 94 ≤ m.v 111 → False := by
  intro e alt
  rw [perm236 m, perm257 m] at e
  rw [perm136 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c8862 (m : Model) : m.v 95 = m.v 110 → m.outer 1911 → m.v 159 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm137 m, perm156 m] at e
  rw [perm237 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8865 (m : Model) : m.v 95 = m.v 110 → ¬ m.outer 1911 → m.v 302 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm137 m, perm156 m] at e
  rw [perm456 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8869 (m : Model) : m.v 159 = m.v 174 → ¬ m.outer 1911 → m.v 31 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm237 m, perm256 m] at e
  rw [perm037 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8872 (m : Model) : m.v 159 = m.v 174 → m.outer 1911 → m.v 231 ≤ m.v 302 → False := by
  intro e p alt
  rw [perm237 m, perm256 m] at e
  rw [perm437 m, perm456 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8876 (m : Model) : m.v 231 = m.v 302 → m.outer 1911 → m.v 46 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm437 m, perm456 m] at e
  rw [perm056 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8881 (m : Model) : m.v 231 = m.v 302 → ¬ m.outer 1911 → m.v 159 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm437 m, perm456 m] at e
  rw [perm237 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8882 (m : Model) : m.v 31 = m.v 46 → m.v 95 = m.v 110 → False := by
  intro e e₂
  rw [perm037 m, perm056 m] at e
  rw [perm137 m, perm156 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8883 (m : Model) : m.v 31 = m.v 46 → m.v 159 = m.v 174 → False := by
  intro e e₂
  rw [perm037 m, perm056 m] at e
  rw [perm237 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8885 (m : Model) : m.v 95 = m.v 110 → m.v 159 = m.v 174 → False := by
  intro e e₂
  rw [perm137 m, perm156 m] at e
  rw [perm237 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8887 (m : Model) : m.v 159 = m.v 174 → m.v 231 = m.v 302 → False := by
  intro e e₂
  rw [perm237 m, perm256 m] at e
  rw [perm437 m, perm456 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8927 (m : Model) : m.v 166 = m.v 175 → m.v 102 ≤ m.v 111 → False := by
  intro e alt
  rw [perm246 m, perm257 m] at e
  rw [perm146 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c8944 (m : Model) : m.v 39 = m.v 46 → m.outer 2423 → m.v 167 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm047 m, perm056 m] at e
  rw [perm247 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8947 (m : Model) : m.v 39 = m.v 46 → ¬ m.outer 2423 → m.v 238 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm047 m, perm056 m] at e
  rw [perm356 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8950 (m : Model) : m.v 103 = m.v 110 → m.outer 2423 → m.v 46 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm056 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8951 (m : Model) : m.v 103 = m.v 110 → ¬ m.outer 2423 → m.v 39 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm047 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8952 (m : Model) : m.v 103 = m.v 110 → m.outer 2423 → m.v 167 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm247 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8953 (m : Model) : m.v 103 = m.v 110 → ¬ m.outer 2423 → m.v 174 ≤ m.v 167 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm256 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8954 (m : Model) : m.v 103 = m.v 110 → m.outer 2423 → m.v 231 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm347 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8955 (m : Model) : m.v 103 = m.v 110 → ¬ m.outer 2423 → m.v 238 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm356 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8958 (m : Model) : m.v 167 = m.v 174 → m.outer 2423 → m.v 46 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm056 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8959 (m : Model) : m.v 167 = m.v 174 → ¬ m.outer 2423 → m.v 39 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm047 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8961 (m : Model) : m.v 167 = m.v 174 → ¬ m.outer 2423 → m.v 103 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm147 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8962 (m : Model) : m.v 167 = m.v 174 → m.outer 2423 → m.v 231 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm347 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8963 (m : Model) : m.v 167 = m.v 174 → ¬ m.outer 2423 → m.v 238 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm356 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8972 (m : Model) : m.v 39 = m.v 46 → m.v 103 = m.v 110 → False := by
  intro e e₂
  rw [perm047 m, perm056 m] at e
  rw [perm147 m, perm156 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8973 (m : Model) : m.v 39 = m.v 46 → m.v 167 = m.v 174 → False := by
  intro e e₂
  rw [perm047 m, perm056 m] at e
  rw [perm247 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8974 (m : Model) : m.v 39 = m.v 46 → m.v 231 = m.v 238 → False := by
  intro e e₂
  rw [perm047 m, perm056 m] at e
  rw [perm347 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8975 (m : Model) : m.v 103 = m.v 110 → m.v 167 = m.v 174 → False := by
  intro e e₂
  rw [perm147 m, perm156 m] at e
  rw [perm247 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8976 (m : Model) : m.v 103 = m.v 110 → m.v 231 = m.v 238 → False := by
  intro e e₂
  rw [perm147 m, perm156 m] at e
  rw [perm347 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8977 (m : Model) : m.v 167 = m.v 174 → m.v 231 = m.v 238 → False := by
  intro e e₂
  rw [perm247 m, perm256 m] at e
  rw [perm347 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8978 (m : Model) : ¬ m.q 83 = 1 → ¬ m.q 84 = 1 → ¬ m.q 92 = 1 → ¬ m.q 156 = 1 → ¬ m.q 668 = 1 → ¬ m.v 12 = m.v 156 → ¬ m.v 20 = m.v 92 → ¬ m.v 28 = m.v 84 → ¬ m.v 11 = m.v 156 → ¬ m.v 19 = m.v 92 → ¬ m.v 28 = m.v 83 → ¬ m.v 10 = m.v 156 → ¬ m.v 19 = m.v 84 → ¬ m.v 20 = m.v 83 → ¬ m.v 10 = m.v 92 → ¬ m.v 11 = m.v 84 → ¬ m.v 12 = m.v 83 → ¬ m.v 10 = m.v 28 → ¬ m.v 11 = m.v 20 → ¬ m.v 12 = m.v 19 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 4]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8979 (m : Model) : ¬ m.q 83 = 1 → ¬ m.q 85 = 1 → ¬ m.q 93 = 1 → ¬ m.q 157 = 1 → ¬ m.q 669 = 1 → ¬ m.v 13 = m.v 157 → ¬ m.v 21 = m.v 93 → ¬ m.v 29 = m.v 85 → ¬ m.v 11 = m.v 157 → ¬ m.v 19 = m.v 93 → ¬ m.v 29 = m.v 83 → ¬ m.v 10 = m.v 157 → ¬ m.v 19 = m.v 85 → ¬ m.v 21 = m.v 83 → ¬ m.v 10 = m.v 93 → ¬ m.v 11 = m.v 85 → ¬ m.v 13 = m.v 83 → ¬ m.v 10 = m.v 29 → ¬ m.v 11 = m.v 21 → ¬ m.v 13 = m.v 19 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8980 (m : Model) : ¬ m.q 83 = 1 → ¬ m.q 86 = 1 → ¬ m.q 94 = 1 → ¬ m.q 158 = 1 → ¬ m.q 670 = 1 → ¬ m.v 14 = m.v 158 → ¬ m.v 22 = m.v 94 → ¬ m.v 30 = m.v 86 → ¬ m.v 11 = m.v 158 → ¬ m.v 19 = m.v 94 → ¬ m.v 30 = m.v 83 → ¬ m.v 10 = m.v 158 → ¬ m.v 19 = m.v 86 → ¬ m.v 22 = m.v 83 → ¬ m.v 10 = m.v 94 → ¬ m.v 11 = m.v 86 → ¬ m.v 14 = m.v 83 → ¬ m.v 10 = m.v 30 → ¬ m.v 11 = m.v 22 → ¬ m.v 14 = m.v 19 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8981 (m : Model) : ¬ m.q 83 = 1 → ¬ m.q 87 = 1 → ¬ m.q 95 = 1 → ¬ m.q 159 = 1 → ¬ m.q 671 = 1 → ¬ m.v 15 = m.v 159 → ¬ m.v 23 = m.v 95 → ¬ m.v 31 = m.v 87 → ¬ m.v 11 = m.v 159 → ¬ m.v 19 = m.v 95 → ¬ m.v 31 = m.v 83 → ¬ m.v 10 = m.v 159 → ¬ m.v 19 = m.v 87 → ¬ m.v 23 = m.v 83 → ¬ m.v 10 = m.v 95 → ¬ m.v 11 = m.v 87 → ¬ m.v 15 = m.v 83 → ¬ m.v 10 = m.v 31 → ¬ m.v 11 = m.v 23 → ¬ m.v 15 = m.v 19 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8982 (m : Model) : ¬ m.q 84 = 1 → ¬ m.q 85 = 1 → ¬ m.q 101 = 1 → ¬ m.q 165 = 1 → ¬ m.q 677 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 21 = m.v 101 → ¬ m.v 37 = m.v 85 → ¬ m.v 12 = m.v 165 → ¬ m.v 20 = m.v 101 → ¬ m.v 37 = m.v 84 → ¬ m.v 10 = m.v 165 → ¬ m.v 20 = m.v 85 → ¬ m.v 21 = m.v 84 → ¬ m.v 10 = m.v 101 → ¬ m.v 12 = m.v 85 → ¬ m.v 13 = m.v 84 → ¬ m.v 10 = m.v 37 → ¬ m.v 12 = m.v 21 → ¬ m.v 13 = m.v 20 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8983 (m : Model) : ¬ m.q 84 = 1 → ¬ m.q 86 = 1 → ¬ m.q 102 = 1 → ¬ m.q 166 = 1 → ¬ m.q 678 = 1 → ¬ m.v 14 = m.v 166 → ¬ m.v 22 = m.v 102 → ¬ m.v 38 = m.v 86 → ¬ m.v 12 = m.v 166 → ¬ m.v 20 = m.v 102 → ¬ m.v 38 = m.v 84 → ¬ m.v 10 = m.v 166 → ¬ m.v 20 = m.v 86 → ¬ m.v 22 = m.v 84 → ¬ m.v 10 = m.v 102 → ¬ m.v 12 = m.v 86 → ¬ m.v 14 = m.v 84 → ¬ m.v 10 = m.v 38 → ¬ m.v 12 = m.v 22 → ¬ m.v 14 = m.v 20 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8984 (m : Model) : ¬ m.q 84 = 1 → ¬ m.q 87 = 1 → ¬ m.q 103 = 1 → ¬ m.q 167 = 1 → ¬ m.q 679 = 1 → ¬ m.v 15 = m.v 167 → ¬ m.v 23 = m.v 103 → ¬ m.v 39 = m.v 87 → ¬ m.v 12 = m.v 167 → ¬ m.v 20 = m.v 103 → ¬ m.v 39 = m.v 84 → ¬ m.v 10 = m.v 167 → ¬ m.v 20 = m.v 87 → ¬ m.v 23 = m.v 84 → ¬ m.v 10 = m.v 103 → ¬ m.v 12 = m.v 87 → ¬ m.v 15 = m.v 84 → ¬ m.v 10 = m.v 39 → ¬ m.v 12 = m.v 23 → ¬ m.v 15 = m.v 20 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 4, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8985 (m : Model) : ¬ m.q 85 = 1 → ¬ m.q 86 = 1 → ¬ m.q 110 = 1 → ¬ m.q 174 = 1 → ¬ m.q 686 = 1 → ¬ m.v 14 = m.v 174 → ¬ m.v 22 = m.v 110 → ¬ m.v 46 = m.v 86 → ¬ m.v 13 = m.v 174 → ¬ m.v 21 = m.v 110 → ¬ m.v 46 = m.v 85 → ¬ m.v 10 = m.v 174 → ¬ m.v 21 = m.v 86 → ¬ m.v 22 = m.v 85 → ¬ m.v 10 = m.v 110 → ¬ m.v 13 = m.v 86 → ¬ m.v 14 = m.v 85 → ¬ m.v 10 = m.v 46 → ¬ m.v 13 = m.v 22 → ¬ m.v 14 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8986 (m : Model) : ¬ m.q 85 = 1 → ¬ m.q 87 = 1 → ¬ m.q 111 = 1 → ¬ m.q 175 = 1 → ¬ m.q 687 = 1 → ¬ m.v 15 = m.v 175 → ¬ m.v 23 = m.v 111 → ¬ m.v 47 = m.v 87 → ¬ m.v 13 = m.v 175 → ¬ m.v 21 = m.v 111 → ¬ m.v 47 = m.v 85 → ¬ m.v 10 = m.v 175 → ¬ m.v 21 = m.v 87 → ¬ m.v 23 = m.v 85 → ¬ m.v 10 = m.v 111 → ¬ m.v 13 = m.v 87 → ¬ m.v 15 = m.v 85 → ¬ m.v 10 = m.v 47 → ¬ m.v 13 = m.v 23 → ¬ m.v 15 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8988 (m : Model) : ¬ m.q 92 = 1 → ¬ m.q 93 = 1 → ¬ m.q 101 = 1 → ¬ m.q 229 = 1 → ¬ m.q 741 = 1 → ¬ m.v 13 = m.v 229 → ¬ m.v 29 = m.v 101 → ¬ m.v 37 = m.v 93 → ¬ m.v 12 = m.v 229 → ¬ m.v 28 = m.v 101 → ¬ m.v 37 = m.v 92 → ¬ m.v 11 = m.v 229 → ¬ m.v 28 = m.v 93 → ¬ m.v 29 = m.v 92 → ¬ m.v 11 = m.v 101 → ¬ m.v 12 = m.v 93 → ¬ m.v 13 = m.v 92 → ¬ m.v 11 = m.v 37 → ¬ m.v 12 = m.v 29 → ¬ m.v 13 = m.v 28 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8989 (m : Model) : ¬ m.q 92 = 1 → ¬ m.q 94 = 1 → ¬ m.q 102 = 1 → ¬ m.q 230 = 1 → ¬ m.q 742 = 1 → ¬ m.v 14 = m.v 230 → ¬ m.v 30 = m.v 102 → ¬ m.v 38 = m.v 94 → ¬ m.v 12 = m.v 230 → ¬ m.v 28 = m.v 102 → ¬ m.v 38 = m.v 92 → ¬ m.v 11 = m.v 230 → ¬ m.v 28 = m.v 94 → ¬ m.v 30 = m.v 92 → ¬ m.v 11 = m.v 102 → ¬ m.v 12 = m.v 94 → ¬ m.v 14 = m.v 92 → ¬ m.v 11 = m.v 38 → ¬ m.v 12 = m.v 30 → ¬ m.v 14 = m.v 28 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8990 (m : Model) : ¬ m.q 92 = 1 → ¬ m.q 95 = 1 → ¬ m.q 103 = 1 → ¬ m.q 231 = 1 → ¬ m.q 743 = 1 → ¬ m.v 15 = m.v 231 → ¬ m.v 31 = m.v 103 → ¬ m.v 39 = m.v 95 → ¬ m.v 12 = m.v 231 → ¬ m.v 28 = m.v 103 → ¬ m.v 39 = m.v 92 → ¬ m.v 11 = m.v 231 → ¬ m.v 28 = m.v 95 → ¬ m.v 31 = m.v 92 → ¬ m.v 11 = m.v 103 → ¬ m.v 12 = m.v 95 → ¬ m.v 15 = m.v 92 → ¬ m.v 11 = m.v 39 → ¬ m.v 12 = m.v 31 → ¬ m.v 15 = m.v 28 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 4, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h

theorem c8991 (m : Model) : ¬ m.q 93 = 1 → ¬ m.q 94 = 1 → ¬ m.q 110 = 1 → ¬ m.q 238 = 1 → ¬ m.q 750 = 1 → ¬ m.v 14 = m.v 238 → ¬ m.v 30 = m.v 110 → ¬ m.v 46 = m.v 94 → ¬ m.v 13 = m.v 238 → ¬ m.v 29 = m.v 110 → ¬ m.v 46 = m.v 93 → ¬ m.v 11 = m.v 238 → ¬ m.v 29 = m.v 94 → ¬ m.v 30 = m.v 93 → ¬ m.v 11 = m.v 110 → ¬ m.v 13 = m.v 94 → ¬ m.v 14 = m.v 93 → ¬ m.v 11 = m.v 46 → ¬ m.v 13 = m.v 30 → ¬ m.v 14 = m.v 29 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact n12 h
  · exact n9 h
  · exact n6 h
  · exact n13 h
  · exact n10 h
  · exact n3 h
  · exact n14 h
  · exact n11 h
  · exact n0 h
  · exact n7 h
  · exact n4 h
  · exact n8 h
  · exact n1 h
  · exact n5 h
  · exact n2 h


end RectangularCircumradii.Signed.GPEight
