import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c7342 (m : Model) : m.v 41 = m.v 193 → m.outer 194 → m.v 102 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7345 (m : Model) : m.v 41 = m.v 193 → ¬ m.outer 194 → m.v 195 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm623 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7352 (m : Model) : m.v 51 = m.v 195 → m.outer 194 → m.v 102 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm605 m, perm623 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7355 (m : Model) : m.v 51 = m.v 195 → ¬ m.outer 194 → m.v 41 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm605 m, perm623 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7359 (m : Model) : m.v 51 = m.v 195 → ¬ m.outer 194 → m.v 197 ≤ m.v 53 → False := by
  intro e p alt
  rw [perm605 m, perm623 m] at e
  rw [perm823 m, perm805 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7381 (m : Model) : m.v 14 = m.v 102 → m.v 51 = m.v 195 → False := by
  intro e e₂
  rw [perm105 m, perm123 m] at e
  rw [perm605 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7384 (m : Model) : m.v 41 = m.v 193 → m.v 51 = m.v 195 → False := by
  intro e e₂
  rw [perm405 m, perm423 m] at e
  rw [perm605 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 9) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7392 (m : Model) : m.v 11 = m.v 114 → m.v 285 ≤ m.v 22 → False := by
  intro e alt
  rw [perm102 m, perm136 m] at e
  rw [perm436 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c7393 (m : Model) : m.v 11 = m.v 114 → m.v 294 ≤ m.v 23 → False := by
  intro e alt
  rw [perm102 m, perm136 m] at e
  rw [perm536 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c7433 (m : Model) : m.v 12 = m.v 105 → m.v 213 ≤ m.v 32 → False := by
  intro e alt
  rw [perm103 m, perm126 m] at e
  rw [perm526 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c7472 (m : Model) : m.v 15 = m.v 102 → m.outer 195 → m.v 42 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7475 (m : Model) : m.v 15 = m.v 102 → ¬ m.outer 195 → m.v 194 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm523 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7477 (m : Model) : m.v 15 = m.v 102 → ¬ m.outer 195 → m.v 196 ≤ m.v 61 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm723 m, perm706 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7482 (m : Model) : m.v 42 = m.v 193 → m.outer 195 → m.v 102 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm406 m, perm423 m] at e
  rw [perm123 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7485 (m : Model) : m.v 42 = m.v 193 → ¬ m.outer 195 → m.v 194 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm406 m, perm423 m] at e
  rw [perm523 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 9) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7489 (m : Model) : m.v 42 = m.v 193 → ¬ m.outer 195 → m.v 197 ≤ m.v 62 → False := by
  intro e p alt
  rw [perm406 m, perm423 m] at e
  rw [perm823 m, perm806 m] at alt
  apply strict_cross (m.hp 8) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7492 (m : Model) : m.v 51 = m.v 194 → m.outer 195 → m.v 102 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm506 m, perm523 m] at e
  rw [perm123 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7499 (m : Model) : m.v 51 = m.v 194 → ¬ m.outer 195 → m.v 197 ≤ m.v 62 → False := by
  intro e p alt
  rw [perm506 m, perm523 m] at e
  rw [perm823 m, perm806 m] at alt
  apply strict_cross (m.hp 8) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7520 (m : Model) : m.v 15 = m.v 102 → m.v 42 = m.v 193 → False := by
  intro e e₂
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7521 (m : Model) : m.v 15 = m.v 102 → m.v 51 = m.v 194 → False := by
  intro e e₂
  rw [perm106 m, perm123 m] at e
  rw [perm506 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7673 (m : Model) : m.v 11 = m.v 116 → m.v 296 ≤ m.v 23 → False := by
  intro e alt
  rw [perm102 m, perm138 m] at e
  rw [perm538 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c7902 (m : Model) : m.v 32 = m.v 193 → m.outer 203 → m.v 103 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7905 (m : Model) : m.v 32 = m.v 193 → ¬ m.outer 203 → m.v 204 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm624 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7952 (m : Model) : m.v 11 = m.v 123 → m.v 285 ≤ m.v 21 → False := by
  intro e alt
  rw [perm102 m, perm146 m] at e
  rw [perm346 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c8032 (m : Model) : m.v 15 = m.v 103 → m.outer 204 → m.v 33 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm106 m, perm124 m] at e
  rw [perm306 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c8035 (m : Model) : m.v 15 = m.v 103 → ¬ m.outer 204 → m.v 203 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm106 m, perm124 m] at e
  rw [perm524 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8042 (m : Model) : m.v 33 = m.v 193 → m.outer 204 → m.v 103 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm306 m, perm324 m] at e
  rw [perm124 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8045 (m : Model) : m.v 33 = m.v 193 → ¬ m.outer 204 → m.v 203 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm306 m, perm324 m] at e
  rw [perm524 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8080 (m : Model) : m.v 15 = m.v 103 → m.v 33 = m.v 193 → False := by
  intro e e₂
  rw [perm106 m, perm124 m] at e
  rw [perm306 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c8413 (m : Model) : m.v 14 = m.v 105 → m.v 204 ≤ m.v 41 → False := by
  intro e alt
  rw [perm105 m, perm126 m] at e
  rw [perm426 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c8462 (m : Model) : m.v 33 = m.v 194 → m.outer 213 → m.v 104 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm306 m, perm325 m] at e
  rw [perm125 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c8465 (m : Model) : m.v 33 = m.v 194 → ¬ m.outer 213 → m.v 203 ≤ m.v 42 → False := by
  intro e p alt
  rw [perm306 m, perm325 m] at e
  rw [perm425 m, perm406 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c8500 (m : Model) : m.v 15 = m.v 104 → m.v 33 = m.v 194 → False := by
  intro e e₂
  rw [perm106 m, perm125 m] at e
  rw [perm306 m, perm325 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c9302 (m : Model) : m.v 23 = m.v 193 → m.outer 284 → m.v 112 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm134 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c9305 (m : Model) : m.v 23 = m.v 193 → ¬ m.outer 284 → m.v 285 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm634 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c9347 (m : Model) : m.v 51 = m.v 285 → m.v 52 = m.v 286 → False := by
  intro e e₂
  rw [perm605 m, perm634 m] at e
  rw [perm705 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 9) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c9442 (m : Model) : m.v 24 = m.v 193 → m.outer 285 → m.v 112 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm206 m, perm234 m] at e
  rw [perm134 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c9445 (m : Model) : m.v 24 = m.v 193 → ¬ m.outer 285 → m.v 284 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm206 m, perm234 m] at e
  rw [perm534 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c9686 (m : Model) : m.v 41 = m.v 296 → m.v 305 ≤ m.v 42 → False := by
  intro e alt
  rw [perm504 m, perm538 m] at e
  rw [perm638 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 8) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c9772 (m : Model) : m.v 12 = m.v 132 → m.v 213 ≤ m.v 21 → False := by
  intro e alt
  rw [perm103 m, perm156 m] at e
  rw [perm256 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c9812 (m : Model) : m.v 14 = m.v 114 → m.v 195 ≤ m.v 23 → False := by
  intro e alt
  rw [perm105 m, perm136 m] at e
  rw [perm236 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c10106 (m : Model) : m.v 41 = m.v 287 → m.v 305 ≤ m.v 51 → False := by
  intro e alt
  rw [perm405 m, perm438 m] at e
  rw [perm638 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 8) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c10619 (m : Model) : m.v 22 = m.v 213 → m.v 294 ≤ m.v 31 → False := by
  intro e alt
  rw [perm204 m, perm256 m] at e
  rw [perm356 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c10659 (m : Model) : m.v 23 = m.v 204 → m.v 285 ≤ m.v 32 → False := by
  intro e alt
  rw [perm205 m, perm246 m] at e
  rw [perm346 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c10906 (m : Model) : m.v 31 = m.v 296 → m.v 467 ≤ m.v 42 → False := by
  intro e alt
  rw [perm304 m, perm358 m] at e
  rw [perm658 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c10946 (m : Model) : m.v 32 = m.v 287 → m.v 386 ≤ m.v 51 → False := by
  intro e alt
  rw [perm305 m, perm348 m] at e
  rw [perm648 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c12038 (m : Model) : m.v 107 = m.v 287 → m.v 105 ≤ m.v 285 → False := by
  intro e alt
  rw [perm812 m, perm834 m] at e
  rw [perm612 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c12078 (m : Model) : m.v 116 = m.v 206 → m.v 114 ≤ m.v 204 → False := by
  intro e alt
  rw [perm813 m, perm824 m] at e
  rw [perm613 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c12112 (m : Model) : m.v 123 = m.v 195 → m.outer 922 → m.v 21 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm614 m, perm623 m] at e
  rw [perm023 m, perm014 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c12115 (m : Model) : m.v 123 = m.v 195 → ¬ m.outer 922 → m.v 122 ≤ m.v 194 → False := by
  intro e p alt
  rw [perm614 m, perm623 m] at e
  rw [perm514 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c12140 (m : Model) : m.v 13 = m.v 21 → m.v 122 = m.v 194 → False := by
  intro e e₂
  rw [perm014 m, perm023 m] at e
  rw [perm514 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c12141 (m : Model) : m.v 13 = m.v 21 → m.v 123 = m.v 195 → False := by
  intro e e₂
  rw [perm014 m, perm023 m] at e
  rw [perm614 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c12148 (m : Model) : m.v 123 = m.v 195 → m.v 125 = m.v 197 → False := by
  intro e e₂
  rw [perm614 m, perm623 m] at e
  rw [perm814 m, perm823 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 9) ≠ 8) (one_anchor (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c12167 (m : Model) : m.v 105 = m.v 294 → m.v 296 ≤ m.v 107 → False := by
  intro e alt
  rw [perm612 m, perm635 m] at e
  rw [perm835 m, perm812 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c12173 (m : Model) : m.v 106 = m.v 295 → m.v 296 ≤ m.v 107 → False := by
  intro e alt
  rw [perm712 m, perm735 m] at e
  rw [perm835 m, perm812 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c12207 (m : Model) : m.v 114 = m.v 213 → m.v 215 ≤ m.v 116 → False := by
  intro e alt
  rw [perm613 m, perm625 m] at e
  rw [perm825 m, perm813 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c12213 (m : Model) : m.v 115 = m.v 214 → m.v 215 ≤ m.v 116 → False := by
  intro e alt
  rw [perm713 m, perm725 m] at e
  rw [perm825 m, perm813 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c12232 (m : Model) : m.v 14 = m.v 21 → m.outer 923 → m.v 122 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c12235 (m : Model) : m.v 14 = m.v 21 → ¬ m.outer 923 → m.v 195 ≤ m.v 132 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm623 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c12237 (m : Model) : m.v 14 = m.v 21 → ¬ m.outer 923 → m.v 196 ≤ m.v 133 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm723 m, perm715 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c12239 (m : Model) : m.v 14 = m.v 21 → ¬ m.outer 923 → m.v 197 ≤ m.v 134 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm823 m, perm815 m] at alt
  apply strict_cross (m.hp 8) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c12293 (m : Model) : m.v 11 = m.v 33 → m.v 294 ≤ m.v 104 → False := by
  intro e alt
  rw [perm012 m, perm036 m] at e
  rw [perm536 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c12332 (m : Model) : m.v 12 = m.v 24 → m.v 204 ≤ m.v 112 → False := by
  intro e alt
  rw [perm013 m, perm026 m] at e
  rw [perm426 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c12333 (m : Model) : m.v 12 = m.v 24 → m.v 213 ≤ m.v 113 → False := by
  intro e alt
  rw [perm013 m, perm026 m] at e
  rw [perm526 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c12472 (m : Model) : m.v 12 = m.v 25 → m.v 205 ≤ m.v 112 → False := by
  intro e alt
  rw [perm013 m, perm027 m] at e
  rw [perm427 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c12573 (m : Model) : m.v 11 = m.v 35 → m.v 296 ≤ m.v 104 → False := by
  intro e alt
  rw [perm012 m, perm038 m] at e
  rw [perm538 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 8) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c12792 (m : Model) : m.v 14 = m.v 22 → m.outer 932 → m.v 113 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c12795 (m : Model) : m.v 14 = m.v 22 → ¬ m.outer 932 → m.v 204 ≤ m.v 132 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm624 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c12852 (m : Model) : m.v 11 = m.v 42 → m.v 285 ≤ m.v 102 → False := by
  intro e alt
  rw [perm012 m, perm046 m] at e
  rw [perm346 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c12892 (m : Model) : m.v 13 = m.v 24 → m.v 195 ≤ m.v 112 → False := by
  intro e alt
  rw [perm014 m, perm026 m] at e
  rw [perm326 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt


end RectangularCircumradii.Signed.Nine
