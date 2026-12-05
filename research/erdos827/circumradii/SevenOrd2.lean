import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c511 (m : Model) : m.v 25 = m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_eq_left

theorem c512 (m : Model) : m.v 25 = m.v 67 → ¬ m.v 67 ≤ m.v 25 → False := neg_eq_right

theorem c513 (m : Model) : m.v 25 = m.v 67 → m.outer 66 → m.v 26 ≤ m.v 68 → False := by
  intro e p alt
  rw [perm403 m, perm412 m] at e
  rw [perm503 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c514 (m : Model) : m.v 25 = m.v 67 → ¬ m.outer 66 → m.v 68 ≤ m.v 26 → False := by
  intro e p alt
  rw [perm403 m, perm412 m] at e
  rw [perm512 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c515 (m : Model) : m.v 25 = m.v 67 → m.outer 66 → m.v 27 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm403 m, perm412 m] at e
  rw [perm603 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c516 (m : Model) : m.v 25 = m.v 67 → ¬ m.outer 66 → m.v 69 ≤ m.v 27 → False := by
  intro e p alt
  rw [perm403 m, perm412 m] at e
  rw [perm612 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c517 (m : Model) : m.v 26 = m.v 68 → ¬ m.v 26 ≤ m.v 68 → False := neg_eq_left

theorem c518 (m : Model) : m.v 26 = m.v 68 → ¬ m.v 68 ≤ m.v 26 → False := neg_eq_right

theorem c519 (m : Model) : m.v 26 = m.v 68 → m.outer 66 → m.v 67 ≤ m.v 25 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c520 (m : Model) : m.v 26 = m.v 68 → ¬ m.outer 66 → m.v 25 ≤ m.v 67 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c521 (m : Model) : m.v 26 = m.v 68 → m.outer 66 → m.v 27 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm603 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c522 (m : Model) : m.v 26 = m.v 68 → ¬ m.outer 66 → m.v 69 ≤ m.v 27 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm612 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c523 (m : Model) : m.v 27 = m.v 69 → ¬ m.v 27 ≤ m.v 69 → False := neg_eq_left

theorem c524 (m : Model) : m.v 27 = m.v 69 → ¬ m.v 69 ≤ m.v 27 → False := neg_eq_right

theorem c525 (m : Model) : m.v 27 = m.v 69 → m.outer 66 → m.v 67 ≤ m.v 25 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c526 (m : Model) : m.v 27 = m.v 69 → ¬ m.outer 66 → m.v 25 ≤ m.v 67 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c527 (m : Model) : m.v 27 = m.v 69 → m.outer 66 → m.v 68 ≤ m.v 26 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm512 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c528 (m : Model) : m.v 27 = m.v 69 → ¬ m.outer 66 → m.v 26 ≤ m.v 68 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm503 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c529 (m : Model) : m.v 25 = m.v 67 → m.v 26 = m.v 68 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm503 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c530 (m : Model) : m.v 25 = m.v 67 → m.v 27 = m.v 69 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm603 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c531 (m : Model) : m.v 26 = m.v 68 → m.v 27 = m.v 69 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm603 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c532 (m : Model) : m.v 10 = m.v 123 → ¬ m.v 10 ≤ m.v 123 → False := neg_eq_left

theorem c533 (m : Model) : m.v 10 = m.v 123 → ¬ m.v 123 ≤ m.v 10 → False := neg_eq_right

theorem c534 (m : Model) : m.v 10 = m.v 123 → m.v 131 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm324 m] at e
  rw [perm524 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c535 (m : Model) : m.v 10 = m.v 123 → m.v 132 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm324 m] at e
  rw [perm624 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c536 (m : Model) : m.v 12 = m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_eq_left

theorem c537 (m : Model) : m.v 12 = m.v 131 → ¬ m.v 131 ≤ m.v 12 → False := neg_eq_right

theorem c539 (m : Model) : m.v 12 = m.v 131 → m.v 132 ≤ m.v 13 → False := by
  intro e alt
  rw [perm501 m, perm524 m] at e
  rw [perm624 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c540 (m : Model) : m.v 13 = m.v 132 → ¬ m.v 13 ≤ m.v 132 → False := neg_eq_left

theorem c541 (m : Model) : m.v 13 = m.v 132 → ¬ m.v 132 ≤ m.v 13 → False := neg_eq_right

theorem c543 (m : Model) : m.v 13 = m.v 132 → m.v 12 ≤ m.v 131 → False := by
  intro e alt
  rw [perm601 m, perm624 m] at e
  rw [perm501 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c546 (m : Model) : m.v 12 = m.v 131 → m.v 13 = m.v 132 → False := by
  intro e e₂
  rw [perm501 m, perm524 m] at e
  rw [perm601 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c547 (m : Model) : m.v 17 = m.v 74 → ¬ m.v 17 ≤ m.v 74 → False := neg_eq_left

theorem c548 (m : Model) : m.v 17 = m.v 74 → ¬ m.v 74 ≤ m.v 17 → False := neg_eq_right

theorem c549 (m : Model) : m.v 17 = m.v 74 → m.v 82 ≤ m.v 19 → False := by
  intro e alt
  rw [perm302 m, perm314 m] at e
  rw [perm514 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c550 (m : Model) : m.v 17 = m.v 74 → m.v 83 ≤ m.v 20 → False := by
  intro e alt
  rw [perm302 m, perm314 m] at e
  rw [perm614 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c551 (m : Model) : m.v 19 = m.v 82 → ¬ m.v 19 ≤ m.v 82 → False := neg_eq_left

theorem c552 (m : Model) : m.v 19 = m.v 82 → ¬ m.v 82 ≤ m.v 19 → False := neg_eq_right

theorem c554 (m : Model) : m.v 19 = m.v 82 → m.v 83 ≤ m.v 20 → False := by
  intro e alt
  rw [perm502 m, perm514 m] at e
  rw [perm614 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c555 (m : Model) : m.v 20 = m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_eq_left

theorem c556 (m : Model) : m.v 20 = m.v 83 → ¬ m.v 83 ≤ m.v 20 → False := neg_eq_right

theorem c558 (m : Model) : m.v 20 = m.v 83 → m.v 19 ≤ m.v 82 → False := by
  intro e alt
  rw [perm602 m, perm614 m] at e
  rw [perm502 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c559 (m : Model) : m.v 17 = m.v 74 → m.v 19 = m.v 82 → False := by
  intro e e₂
  rw [perm302 m, perm314 m] at e
  rw [perm502 m, perm514 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c561 (m : Model) : m.v 19 = m.v 82 → m.v 20 = m.v 83 → False := by
  intro e e₂
  rw [perm502 m, perm514 m] at e
  rw [perm602 m, perm614 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c562 (m : Model) : m.v 25 = m.v 66 → ¬ m.v 25 ≤ m.v 66 → False := neg_eq_left

theorem c563 (m : Model) : m.v 25 = m.v 66 → ¬ m.v 66 ≤ m.v 25 → False := neg_eq_right

theorem c568 (m : Model) : m.v 33 = m.v 68 → ¬ m.v 33 ≤ m.v 68 → False := neg_eq_left

theorem c569 (m : Model) : m.v 33 = m.v 68 → ¬ m.v 68 ≤ m.v 33 → False := neg_eq_right

theorem c571 (m : Model) : m.v 33 = m.v 68 → ¬ m.outer 67 → m.v 25 ≤ m.v 66 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm304 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c572 (m : Model) : m.v 33 = m.v 68 → m.outer 67 → m.v 34 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm604 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c574 (m : Model) : m.v 34 = m.v 69 → ¬ m.v 34 ≤ m.v 69 → False := neg_eq_left

theorem c575 (m : Model) : m.v 34 = m.v 69 → ¬ m.v 69 ≤ m.v 34 → False := neg_eq_right

theorem c577 (m : Model) : m.v 34 = m.v 69 → ¬ m.outer 67 → m.v 25 ≤ m.v 66 → False := by
  intro e p alt
  rw [perm604 m, perm612 m] at e
  rw [perm304 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c578 (m : Model) : m.v 34 = m.v 69 → m.outer 67 → m.v 68 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm604 m, perm612 m] at e
  rw [perm512 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c581 (m : Model) : m.v 25 = m.v 66 → m.v 34 = m.v 69 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm604 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c582 (m : Model) : m.v 33 = m.v 68 → m.v 34 = m.v 69 → False := by
  intro e e₂
  rw [perm504 m, perm512 m] at e
  rw [perm604 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c583 (m : Model) : m.v 10 = m.v 124 → ¬ m.v 10 ≤ m.v 124 → False := neg_eq_left

theorem c584 (m : Model) : m.v 10 = m.v 124 → ¬ m.v 124 ≤ m.v 10 → False := neg_eq_right

theorem c585 (m : Model) : m.v 10 = m.v 124 → m.v 131 ≤ m.v 11 → False := by
  intro e alt
  rw [perm301 m, perm325 m] at e
  rw [perm425 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c586 (m : Model) : m.v 10 = m.v 124 → m.v 139 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm325 m] at e
  rw [perm625 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c587 (m : Model) : m.v 11 = m.v 131 → ¬ m.v 11 ≤ m.v 131 → False := neg_eq_left

theorem c588 (m : Model) : m.v 11 = m.v 131 → ¬ m.v 131 ≤ m.v 11 → False := neg_eq_right

theorem c590 (m : Model) : m.v 11 = m.v 131 → m.v 139 ≤ m.v 13 → False := by
  intro e alt
  rw [perm401 m, perm425 m] at e
  rw [perm625 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c591 (m : Model) : m.v 13 = m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_eq_left

theorem c592 (m : Model) : m.v 13 = m.v 139 → ¬ m.v 139 ≤ m.v 13 → False := neg_eq_right

theorem c598 (m : Model) : m.v 17 = m.v 75 → ¬ m.v 17 ≤ m.v 75 → False := neg_eq_left

theorem c599 (m : Model) : m.v 17 = m.v 75 → ¬ m.v 75 ≤ m.v 17 → False := neg_eq_right

theorem c600 (m : Model) : m.v 17 = m.v 75 → m.v 82 ≤ m.v 18 → False := by
  intro e alt
  rw [perm302 m, perm315 m] at e
  rw [perm415 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c601 (m : Model) : m.v 17 = m.v 75 → m.v 90 ≤ m.v 20 → False := by
  intro e alt
  rw [perm302 m, perm315 m] at e
  rw [perm615 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c602 (m : Model) : m.v 18 = m.v 82 → ¬ m.v 18 ≤ m.v 82 → False := neg_eq_left

theorem c603 (m : Model) : m.v 18 = m.v 82 → ¬ m.v 82 ≤ m.v 18 → False := neg_eq_right

theorem c604 (m : Model) : m.v 18 = m.v 82 → m.v 17 ≤ m.v 75 → False := by
  intro e alt
  rw [perm402 m, perm415 m] at e
  rw [perm302 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c605 (m : Model) : m.v 18 = m.v 82 → m.v 90 ≤ m.v 20 → False := by
  intro e alt
  rw [perm402 m, perm415 m] at e
  rw [perm615 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c606 (m : Model) : m.v 20 = m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_eq_left

theorem c607 (m : Model) : m.v 20 = m.v 90 → ¬ m.v 90 ≤ m.v 20 → False := neg_eq_right

theorem c609 (m : Model) : m.v 20 = m.v 90 → m.v 18 ≤ m.v 82 → False := by
  intro e alt
  rw [perm602 m, perm615 m] at e
  rw [perm402 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c612 (m : Model) : m.v 18 = m.v 82 → m.v 20 = m.v 90 → False := by
  intro e e₂
  rw [perm402 m, perm415 m] at e
  rw [perm602 m, perm615 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c613 (m : Model) : m.v 26 = m.v 66 → ¬ m.v 26 ≤ m.v 66 → False := neg_eq_left

theorem c614 (m : Model) : m.v 26 = m.v 66 → ¬ m.v 66 ≤ m.v 26 → False := neg_eq_right

theorem c615 (m : Model) : m.v 26 = m.v 66 → m.outer 68 → m.v 33 ≤ m.v 67 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm405 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c618 (m : Model) : m.v 26 = m.v 66 → ¬ m.outer 68 → m.v 69 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm612 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c619 (m : Model) : m.v 33 = m.v 67 → ¬ m.v 33 ≤ m.v 67 → False := neg_eq_left

theorem c620 (m : Model) : m.v 33 = m.v 67 → ¬ m.v 67 ≤ m.v 33 → False := neg_eq_right

theorem c622 (m : Model) : m.v 33 = m.v 67 → ¬ m.outer 68 → m.v 26 ≤ m.v 66 → False := by
  intro e p alt
  rw [perm405 m, perm412 m] at e
  rw [perm305 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c623 (m : Model) : m.v 33 = m.v 67 → m.outer 68 → m.v 41 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm405 m, perm412 m] at e
  rw [perm605 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c625 (m : Model) : m.v 41 = m.v 69 → ¬ m.v 41 ≤ m.v 69 → False := neg_eq_left

theorem c626 (m : Model) : m.v 41 = m.v 69 → ¬ m.v 69 ≤ m.v 41 → False := neg_eq_right

theorem c631 (m : Model) : m.v 26 = m.v 66 → m.v 33 = m.v 67 → False := by
  intro e e₂
  rw [perm305 m, perm312 m] at e
  rw [perm405 m, perm412 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c632 (m : Model) : m.v 26 = m.v 66 → m.v 41 = m.v 69 → False := by
  intro e e₂
  rw [perm305 m, perm312 m] at e
  rw [perm605 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c634 (m : Model) : m.v 10 = m.v 125 → ¬ m.v 10 ≤ m.v 125 → False := neg_eq_left

theorem c635 (m : Model) : m.v 10 = m.v 125 → ¬ m.v 125 ≤ m.v 10 → False := neg_eq_right

theorem c637 (m : Model) : m.v 10 = m.v 125 → m.v 139 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm326 m] at e
  rw [perm526 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c638 (m : Model) : m.v 11 = m.v 132 → ¬ m.v 11 ≤ m.v 132 → False := neg_eq_left

theorem c639 (m : Model) : m.v 11 = m.v 132 → ¬ m.v 132 ≤ m.v 11 → False := neg_eq_right

theorem c641 (m : Model) : m.v 11 = m.v 132 → m.v 139 ≤ m.v 12 → False := by
  intro e alt
  rw [perm401 m, perm426 m] at e
  rw [perm526 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c642 (m : Model) : m.v 12 = m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_eq_left

theorem c643 (m : Model) : m.v 12 = m.v 139 → ¬ m.v 139 ≤ m.v 12 → False := neg_eq_right

theorem c645 (m : Model) : m.v 12 = m.v 139 → m.v 11 ≤ m.v 132 → False := by
  intro e alt
  rw [perm501 m, perm526 m] at e
  rw [perm401 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c649 (m : Model) : m.v 17 = m.v 76 → ¬ m.v 17 ≤ m.v 76 → False := neg_eq_left

theorem c650 (m : Model) : m.v 17 = m.v 76 → ¬ m.v 76 ≤ m.v 17 → False := neg_eq_right

theorem c652 (m : Model) : m.v 17 = m.v 76 → m.v 90 ≤ m.v 19 → False := by
  intro e alt
  rw [perm302 m, perm316 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c653 (m : Model) : m.v 18 = m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_eq_left

theorem c654 (m : Model) : m.v 18 = m.v 83 → ¬ m.v 83 ≤ m.v 18 → False := neg_eq_right

theorem c656 (m : Model) : m.v 18 = m.v 83 → m.v 90 ≤ m.v 19 → False := by
  intro e alt
  rw [perm402 m, perm416 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c657 (m : Model) : m.v 19 = m.v 90 → ¬ m.v 19 ≤ m.v 90 → False := neg_eq_left

theorem c658 (m : Model) : m.v 19 = m.v 90 → ¬ m.v 90 ≤ m.v 19 → False := neg_eq_right

theorem c660 (m : Model) : m.v 19 = m.v 90 → m.v 18 ≤ m.v 83 → False := by
  intro e alt
  rw [perm502 m, perm516 m] at e
  rw [perm402 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c664 (m : Model) : m.v 27 = m.v 66 → ¬ m.v 27 ≤ m.v 66 → False := neg_eq_left

theorem c665 (m : Model) : m.v 27 = m.v 66 → ¬ m.v 66 ≤ m.v 27 → False := neg_eq_right

theorem c666 (m : Model) : m.v 27 = m.v 66 → m.outer 69 → m.v 34 ≤ m.v 67 → False := by
  intro e p alt
  rw [perm306 m, perm312 m] at e
  rw [perm406 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c669 (m : Model) : m.v 27 = m.v 66 → ¬ m.outer 69 → m.v 68 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm306 m, perm312 m] at e
  rw [perm512 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c670 (m : Model) : m.v 34 = m.v 67 → ¬ m.v 34 ≤ m.v 67 → False := neg_eq_left

theorem c671 (m : Model) : m.v 34 = m.v 67 → ¬ m.v 67 ≤ m.v 34 → False := neg_eq_right

theorem c673 (m : Model) : m.v 34 = m.v 67 → ¬ m.outer 69 → m.v 27 ≤ m.v 66 → False := by
  intro e p alt
  rw [perm406 m, perm412 m] at e
  rw [perm306 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c674 (m : Model) : m.v 34 = m.v 67 → m.outer 69 → m.v 41 ≤ m.v 68 → False := by
  intro e p alt
  rw [perm406 m, perm412 m] at e
  rw [perm506 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c676 (m : Model) : m.v 41 = m.v 68 → ¬ m.v 41 ≤ m.v 68 → False := neg_eq_left

theorem c677 (m : Model) : m.v 41 = m.v 68 → ¬ m.v 68 ≤ m.v 41 → False := neg_eq_right

theorem c682 (m : Model) : m.v 27 = m.v 66 → m.v 34 = m.v 67 → False := by
  intro e e₂
  rw [perm306 m, perm312 m] at e
  rw [perm406 m, perm412 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c685 (m : Model) : m.v 9 = m.v 123 → ¬ m.v 9 ≤ m.v 123 → False := neg_eq_left

theorem c686 (m : Model) : m.v 9 = m.v 123 → ¬ m.v 123 ≤ m.v 9 → False := neg_eq_right

theorem c689 (m : Model) : m.v 12 = m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_eq_left

theorem c690 (m : Model) : m.v 12 = m.v 180 → ¬ m.v 180 ≤ m.v 12 → False := neg_eq_right

theorem c692 (m : Model) : m.v 12 = m.v 180 → m.v 181 ≤ m.v 13 → False := by
  intro e alt
  rw [perm501 m, perm534 m] at e
  rw [perm634 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c693 (m : Model) : m.v 13 = m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_eq_left

theorem c694 (m : Model) : m.v 13 = m.v 181 → ¬ m.v 181 ≤ m.v 13 → False := neg_eq_right

theorem c696 (m : Model) : m.v 13 = m.v 181 → m.v 12 ≤ m.v 180 → False := by
  intro e alt
  rw [perm601 m, perm634 m] at e
  rw [perm501 m, perm534 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c697 (m : Model) : m.v 9 = m.v 123 → m.v 12 = m.v 180 → False := by
  intro e e₂
  rw [perm201 m, perm234 m] at e
  rw [perm501 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c699 (m : Model) : m.v 12 = m.v 180 → m.v 13 = m.v 181 → False := by
  intro e e₂
  rw [perm501 m, perm534 m] at e
  rw [perm601 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c700 (m : Model) : m.v 17 = m.v 67 → ¬ m.v 17 ≤ m.v 67 → False := neg_eq_left

theorem c701 (m : Model) : m.v 17 = m.v 67 → ¬ m.v 67 ≤ m.v 17 → False := neg_eq_right

theorem c702 (m : Model) : m.v 17 = m.v 67 → m.v 82 ≤ m.v 26 → False := by
  intro e alt
  rw [perm203 m, perm214 m] at e
  rw [perm514 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c704 (m : Model) : m.v 26 = m.v 82 → ¬ m.v 26 ≤ m.v 82 → False := neg_eq_left

theorem c705 (m : Model) : m.v 26 = m.v 82 → ¬ m.v 82 ≤ m.v 26 → False := neg_eq_right

theorem c707 (m : Model) : m.v 26 = m.v 82 → m.v 83 ≤ m.v 27 → False := by
  intro e alt
  rw [perm503 m, perm514 m] at e
  rw [perm614 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c708 (m : Model) : m.v 27 = m.v 83 → ¬ m.v 27 ≤ m.v 83 → False := neg_eq_left

theorem c709 (m : Model) : m.v 27 = m.v 83 → ¬ m.v 83 ≤ m.v 27 → False := neg_eq_right

theorem c711 (m : Model) : m.v 27 = m.v 83 → m.v 26 ≤ m.v 82 → False := by
  intro e alt
  rw [perm603 m, perm614 m] at e
  rw [perm503 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c714 (m : Model) : m.v 26 = m.v 82 → m.v 27 = m.v 83 → False := by
  intro e e₂
  rw [perm503 m, perm514 m] at e
  rw [perm603 m, perm614 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c715 (m : Model) : m.v 18 = m.v 66 → ¬ m.v 18 ≤ m.v 66 → False := neg_eq_left

theorem c716 (m : Model) : m.v 18 = m.v 66 → ¬ m.v 66 ≤ m.v 18 → False := neg_eq_right

theorem c718 (m : Model) : m.v 18 = m.v 66 → ¬ m.outer 74 → m.v 75 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm204 m, perm213 m] at e
  rw [perm513 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c721 (m : Model) : m.v 33 = m.v 75 → ¬ m.v 33 ≤ m.v 75 → False := neg_eq_left

theorem c722 (m : Model) : m.v 33 = m.v 75 → ¬ m.v 75 ≤ m.v 33 → False := neg_eq_right

theorem c723 (m : Model) : m.v 33 = m.v 75 → m.outer 74 → m.v 66 ≤ m.v 18 → False := by
  intro e p alt
  rw [perm504 m, perm513 m] at e
  rw [perm213 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c726 (m : Model) : m.v 33 = m.v 75 → ¬ m.outer 74 → m.v 76 ≤ m.v 34 → False := by
  intro e p alt
  rw [perm504 m, perm513 m] at e
  rw [perm613 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c727 (m : Model) : m.v 34 = m.v 76 → ¬ m.v 34 ≤ m.v 76 → False := neg_eq_left

theorem c728 (m : Model) : m.v 34 = m.v 76 → ¬ m.v 76 ≤ m.v 34 → False := neg_eq_right

theorem c729 (m : Model) : m.v 34 = m.v 76 → m.outer 74 → m.v 66 ≤ m.v 18 → False := by
  intro e p alt
  rw [perm604 m, perm613 m] at e
  rw [perm213 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c732 (m : Model) : m.v 34 = m.v 76 → ¬ m.outer 74 → m.v 33 ≤ m.v 75 → False := by
  intro e p alt
  rw [perm604 m, perm613 m] at e
  rw [perm504 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c733 (m : Model) : m.v 18 = m.v 66 → m.v 33 = m.v 75 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm504 m, perm513 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c735 (m : Model) : m.v 33 = m.v 75 → m.v 34 = m.v 76 → False := by
  intro e e₂
  rw [perm504 m, perm513 m] at e
  rw [perm604 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c736 (m : Model) : m.v 9 = m.v 124 → ¬ m.v 9 ≤ m.v 124 → False := neg_eq_left

theorem c737 (m : Model) : m.v 9 = m.v 124 → ¬ m.v 124 ≤ m.v 9 → False := neg_eq_right

theorem c738 (m : Model) : m.v 9 = m.v 124 → m.v 180 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm235 m] at e
  rw [perm435 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c740 (m : Model) : m.v 11 = m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_eq_left

theorem c741 (m : Model) : m.v 11 = m.v 180 → ¬ m.v 180 ≤ m.v 11 → False := neg_eq_right

theorem c742 (m : Model) : m.v 11 = m.v 180 → m.v 9 ≤ m.v 124 → False := by
  intro e alt
  rw [perm401 m, perm435 m] at e
  rw [perm201 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c744 (m : Model) : m.v 13 = m.v 188 → ¬ m.v 13 ≤ m.v 188 → False := neg_eq_left

theorem c745 (m : Model) : m.v 13 = m.v 188 → ¬ m.v 188 ≤ m.v 13 → False := neg_eq_right

theorem c747 (m : Model) : m.v 13 = m.v 188 → m.v 11 ≤ m.v 180 → False := by
  intro e alt
  rw [perm601 m, perm635 m] at e
  rw [perm401 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c748 (m : Model) : m.v 9 = m.v 124 → m.v 11 = m.v 180 → False := by
  intro e e₂
  rw [perm201 m, perm235 m] at e
  rw [perm401 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c750 (m : Model) : m.v 11 = m.v 180 → m.v 13 = m.v 188 → False := by
  intro e e₂
  rw [perm401 m, perm435 m] at e
  rw [perm601 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c751 (m : Model) : m.v 17 = m.v 68 → ¬ m.v 17 ≤ m.v 68 → False := neg_eq_left

theorem c752 (m : Model) : m.v 17 = m.v 68 → ¬ m.v 68 ≤ m.v 17 → False := neg_eq_right

theorem c753 (m : Model) : m.v 17 = m.v 68 → m.v 82 ≤ m.v 25 → False := by
  intro e alt
  rw [perm203 m, perm215 m] at e
  rw [perm415 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c754 (m : Model) : m.v 17 = m.v 68 → m.v 90 ≤ m.v 27 → False := by
  intro e alt
  rw [perm203 m, perm215 m] at e
  rw [perm615 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c755 (m : Model) : m.v 25 = m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_eq_left

theorem c756 (m : Model) : m.v 25 = m.v 82 → ¬ m.v 82 ≤ m.v 25 → False := neg_eq_right

theorem c757 (m : Model) : m.v 25 = m.v 82 → m.v 17 ≤ m.v 68 → False := by
  intro e alt
  rw [perm403 m, perm415 m] at e
  rw [perm203 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c758 (m : Model) : m.v 25 = m.v 82 → m.v 90 ≤ m.v 27 → False := by
  intro e alt
  rw [perm403 m, perm415 m] at e
  rw [perm615 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c759 (m : Model) : m.v 27 = m.v 90 → ¬ m.v 27 ≤ m.v 90 → False := neg_eq_left

theorem c760 (m : Model) : m.v 27 = m.v 90 → ¬ m.v 90 ≤ m.v 27 → False := neg_eq_right

theorem c762 (m : Model) : m.v 27 = m.v 90 → m.v 25 ≤ m.v 82 → False := by
  intro e alt
  rw [perm603 m, perm615 m] at e
  rw [perm403 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c763 (m : Model) : m.v 17 = m.v 68 → m.v 25 = m.v 82 → False := by
  intro e e₂
  rw [perm203 m, perm215 m] at e
  rw [perm403 m, perm415 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c766 (m : Model) : m.v 19 = m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_eq_left

theorem c767 (m : Model) : m.v 19 = m.v 66 → ¬ m.v 66 ≤ m.v 19 → False := neg_eq_right

theorem c768 (m : Model) : m.v 19 = m.v 66 → m.outer 75 → m.v 33 ≤ m.v 74 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm405 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c771 (m : Model) : m.v 19 = m.v 66 → ¬ m.outer 75 → m.v 76 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm613 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c772 (m : Model) : m.v 33 = m.v 74 → ¬ m.v 33 ≤ m.v 74 → False := neg_eq_left

theorem c773 (m : Model) : m.v 33 = m.v 74 → ¬ m.v 74 ≤ m.v 33 → False := neg_eq_right

theorem c774 (m : Model) : m.v 33 = m.v 74 → m.outer 75 → m.v 66 ≤ m.v 19 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm213 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c777 (m : Model) : m.v 33 = m.v 74 → ¬ m.outer 75 → m.v 76 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm613 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c778 (m : Model) : m.v 41 = m.v 76 → ¬ m.v 41 ≤ m.v 76 → False := neg_eq_left

theorem c779 (m : Model) : m.v 41 = m.v 76 → ¬ m.v 76 ≤ m.v 41 → False := neg_eq_right

theorem c784 (m : Model) : m.v 19 = m.v 66 → m.v 33 = m.v 74 → False := by
  intro e e₂
  rw [perm205 m, perm213 m] at e
  rw [perm405 m, perm413 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c787 (m : Model) : m.v 9 = m.v 125 → ¬ m.v 9 ≤ m.v 125 → False := neg_eq_left

theorem c788 (m : Model) : m.v 9 = m.v 125 → ¬ m.v 125 ≤ m.v 9 → False := neg_eq_right

theorem c789 (m : Model) : m.v 9 = m.v 125 → m.v 181 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm236 m] at e
  rw [perm436 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c791 (m : Model) : m.v 11 = m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_eq_left

theorem c792 (m : Model) : m.v 11 = m.v 181 → ¬ m.v 181 ≤ m.v 11 → False := neg_eq_right

theorem c794 (m : Model) : m.v 11 = m.v 181 → m.v 188 ≤ m.v 12 → False := by
  intro e alt
  rw [perm401 m, perm436 m] at e
  rw [perm536 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c795 (m : Model) : m.v 12 = m.v 188 → ¬ m.v 12 ≤ m.v 188 → False := neg_eq_left

theorem c796 (m : Model) : m.v 12 = m.v 188 → ¬ m.v 188 ≤ m.v 12 → False := neg_eq_right

theorem c798 (m : Model) : m.v 12 = m.v 188 → m.v 11 ≤ m.v 181 → False := by
  intro e alt
  rw [perm501 m, perm536 m] at e
  rw [perm401 m, perm436 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c801 (m : Model) : m.v 11 = m.v 181 → m.v 12 = m.v 188 → False := by
  intro e e₂
  rw [perm401 m, perm436 m] at e
  rw [perm501 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c802 (m : Model) : m.v 17 = m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_eq_left

theorem c803 (m : Model) : m.v 17 = m.v 69 → ¬ m.v 69 ≤ m.v 17 → False := neg_eq_right

theorem c804 (m : Model) : m.v 17 = m.v 69 → m.v 83 ≤ m.v 25 → False := by
  intro e alt
  rw [perm203 m, perm216 m] at e
  rw [perm416 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c805 (m : Model) : m.v 17 = m.v 69 → m.v 90 ≤ m.v 26 → False := by
  intro e alt
  rw [perm203 m, perm216 m] at e
  rw [perm516 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c806 (m : Model) : m.v 25 = m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_eq_left

theorem c807 (m : Model) : m.v 25 = m.v 83 → ¬ m.v 83 ≤ m.v 25 → False := neg_eq_right

theorem c808 (m : Model) : m.v 25 = m.v 83 → m.v 17 ≤ m.v 69 → False := by
  intro e alt
  rw [perm403 m, perm416 m] at e
  rw [perm203 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c809 (m : Model) : m.v 25 = m.v 83 → m.v 90 ≤ m.v 26 → False := by
  intro e alt
  rw [perm403 m, perm416 m] at e
  rw [perm516 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c810 (m : Model) : m.v 26 = m.v 90 → ¬ m.v 26 ≤ m.v 90 → False := neg_eq_left

theorem c811 (m : Model) : m.v 26 = m.v 90 → ¬ m.v 90 ≤ m.v 26 → False := neg_eq_right

theorem c813 (m : Model) : m.v 26 = m.v 90 → m.v 25 ≤ m.v 83 → False := by
  intro e alt
  rw [perm503 m, perm516 m] at e
  rw [perm403 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c817 (m : Model) : m.v 20 = m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_eq_left

theorem c818 (m : Model) : m.v 20 = m.v 66 → ¬ m.v 66 ≤ m.v 20 → False := neg_eq_right

theorem c819 (m : Model) : m.v 20 = m.v 66 → m.outer 76 → m.v 34 ≤ m.v 74 → False := by
  intro e p alt
  rw [perm206 m, perm213 m] at e
  rw [perm406 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c822 (m : Model) : m.v 20 = m.v 66 → ¬ m.outer 76 → m.v 75 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm206 m, perm213 m] at e
  rw [perm513 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c823 (m : Model) : m.v 34 = m.v 74 → ¬ m.v 34 ≤ m.v 74 → False := neg_eq_left

theorem c824 (m : Model) : m.v 34 = m.v 74 → ¬ m.v 74 ≤ m.v 34 → False := neg_eq_right

theorem c829 (m : Model) : m.v 41 = m.v 75 → ¬ m.v 41 ≤ m.v 75 → False := neg_eq_left

theorem c830 (m : Model) : m.v 41 = m.v 75 → ¬ m.v 75 ≤ m.v 41 → False := neg_eq_right

theorem c838 (m : Model) : m.v 9 = m.v 131 → ¬ m.v 9 ≤ m.v 131 → False := neg_eq_left

theorem c840 (m : Model) : m.v 9 = m.v 131 → m.v 180 ≤ m.v 10 → False := by
  intro e alt
  rw [perm201 m, perm245 m] at e
  rw [perm345 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c842 (m : Model) : m.v 10 = m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_eq_left

theorem c843 (m : Model) : m.v 10 = m.v 180 → ¬ m.v 180 ≤ m.v 10 → False := neg_eq_right

theorem c846 (m : Model) : m.v 13 = m.v 237 → ¬ m.v 13 ≤ m.v 237 → False := neg_eq_left

theorem c847 (m : Model) : m.v 13 = m.v 237 → ¬ m.v 237 ≤ m.v 13 → False := neg_eq_right

theorem c849 (m : Model) : m.v 13 = m.v 237 → m.v 10 ≤ m.v 180 → False := by
  intro e alt
  rw [perm601 m, perm645 m] at e
  rw [perm301 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c853 (m : Model) : m.v 18 = m.v 68 → ¬ m.v 18 ≤ m.v 68 → False := neg_eq_left

theorem c854 (m : Model) : m.v 18 = m.v 68 → ¬ m.v 68 ≤ m.v 18 → False := neg_eq_right

theorem c855 (m : Model) : m.v 18 = m.v 68 → m.v 75 ≤ m.v 25 → False := by
  intro e alt
  rw [perm204 m, perm215 m] at e
  rw [perm315 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c856 (m : Model) : m.v 18 = m.v 68 → m.v 90 ≤ m.v 34 → False := by
  intro e alt
  rw [perm204 m, perm215 m] at e
  rw [perm615 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c857 (m : Model) : m.v 25 = m.v 75 → ¬ m.v 25 ≤ m.v 75 → False := neg_eq_left

theorem c858 (m : Model) : m.v 25 = m.v 75 → ¬ m.v 75 ≤ m.v 25 → False := neg_eq_right

theorem c859 (m : Model) : m.v 25 = m.v 75 → m.v 18 ≤ m.v 68 → False := by
  intro e alt
  rw [perm304 m, perm315 m] at e
  rw [perm204 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c860 (m : Model) : m.v 25 = m.v 75 → m.v 90 ≤ m.v 34 → False := by
  intro e alt
  rw [perm304 m, perm315 m] at e
  rw [perm615 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c861 (m : Model) : m.v 34 = m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_eq_left

theorem c862 (m : Model) : m.v 34 = m.v 90 → ¬ m.v 90 ≤ m.v 34 → False := neg_eq_right

theorem c863 (m : Model) : m.v 34 = m.v 90 → m.v 18 ≤ m.v 68 → False := by
  intro e alt
  rw [perm604 m, perm615 m] at e
  rw [perm204 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c864 (m : Model) : m.v 34 = m.v 90 → m.v 25 ≤ m.v 75 → False := by
  intro e alt
  rw [perm604 m, perm615 m] at e
  rw [perm304 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c865 (m : Model) : m.v 18 = m.v 68 → m.v 25 = m.v 75 → False := by
  intro e e₂
  rw [perm204 m, perm215 m] at e
  rw [perm304 m, perm315 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c867 (m : Model) : m.v 25 = m.v 75 → m.v 34 = m.v 90 → False := by
  intro e e₂
  rw [perm304 m, perm315 m] at e
  rw [perm604 m, perm615 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c868 (m : Model) : m.v 19 = m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_eq_left

theorem c869 (m : Model) : m.v 19 = m.v 67 → ¬ m.v 67 ≤ m.v 19 → False := neg_eq_right

theorem c870 (m : Model) : m.v 19 = m.v 67 → m.outer 82 → m.v 26 ≤ m.v 74 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm305 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c873 (m : Model) : m.v 19 = m.v 67 → ¬ m.outer 82 → m.v 83 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm614 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c874 (m : Model) : m.v 26 = m.v 74 → ¬ m.v 26 ≤ m.v 74 → False := neg_eq_left


end RectangularCircumradii.Signed.SevenMix
