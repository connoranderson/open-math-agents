import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2366 (m : Model) : m.v 29 = m.v 165 → m.v 167 ≤ m.v 31 → False := by
  intro e alt
  rw [perm503 m, perm524 m] at e
  rw [perm724 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2393 (m : Model) : m.v 37 = m.v 157 → m.outer 156 → m.v 83 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2398 (m : Model) : m.v 37 = m.v 157 → ¬ m.outer 156 → m.v 159 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm723 m, perm704 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2409 (m : Model) : m.v 39 = m.v 159 → m.outer 156 → m.v 83 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm704 m, perm723 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2412 (m : Model) : m.v 39 = m.v 159 → ¬ m.outer 156 → m.v 37 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm704 m, perm723 m] at e
  rw [perm504 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2417 (m : Model) : m.v 12 = m.v 83 → m.v 39 = m.v 159 → False := by
  intro e e₂
  rw [perm104 m, perm123 m] at e
  rw [perm704 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 7) (one_anchor (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2419 (m : Model) : m.v 37 = m.v 157 → m.v 39 = m.v 159 → False := by
  intro e e₂
  rw [perm504 m, perm523 m] at e
  rw [perm704 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2424 (m : Model) : m.v 10 = m.v 93 → m.v 238 ≤ m.v 22 → False := by
  intro e alt
  rw [perm102 m, perm135 m] at e
  rw [perm635 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2429 (m : Model) : m.v 20 = m.v 229 → m.v 238 ≤ m.v 22 → False := by
  intro e alt
  rw [perm402 m, perm435 m] at e
  rw [perm635 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2430 (m : Model) : m.v 20 = m.v 229 → m.v 239 ≤ m.v 23 → False := by
  intro e alt
  rw [perm402 m, perm435 m] at e
  rw [perm735 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2450 (m : Model) : m.v 11 = m.v 85 → m.v 174 ≤ m.v 30 → False := by
  intro e alt
  rw [perm103 m, perm125 m] at e
  rw [perm625 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2455 (m : Model) : m.v 28 = m.v 165 → m.v 174 ≤ m.v 30 → False := by
  intro e alt
  rw [perm403 m, perm425 m] at e
  rw [perm625 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2456 (m : Model) : m.v 28 = m.v 165 → m.v 175 ≤ m.v 31 → False := by
  intro e alt
  rw [perm403 m, perm425 m] at e
  rw [perm725 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2475 (m : Model) : m.v 13 = m.v 83 → m.outer 157 → m.v 37 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2480 (m : Model) : m.v 13 = m.v 83 → ¬ m.outer 157 → m.v 159 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm723 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2483 (m : Model) : m.v 37 = m.v 156 → m.outer 157 → m.v 83 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2488 (m : Model) : m.v 37 = m.v 156 → ¬ m.outer 157 → m.v 159 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm723 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2499 (m : Model) : m.v 47 = m.v 159 → m.outer 157 → m.v 83 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm705 m, perm723 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2502 (m : Model) : m.v 47 = m.v 159 → ¬ m.outer 157 → m.v 37 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm705 m, perm723 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2504 (m : Model) : m.v 47 = m.v 159 → ¬ m.outer 157 → m.v 46 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm705 m, perm723 m] at e
  rw [perm605 m, perm623 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2505 (m : Model) : m.v 13 = m.v 83 → m.v 37 = m.v 156 → False := by
  intro e e₂
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2509 (m : Model) : m.v 37 = m.v 156 → m.v 47 = m.v 159 → False := by
  intro e e₂
  rw [perm405 m, perm423 m] at e
  rw [perm705 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2510 (m : Model) : m.v 46 = m.v 158 → m.v 47 = m.v 159 → False := by
  intro e e₂
  rw [perm605 m, perm623 m] at e
  rw [perm705 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2514 (m : Model) : m.v 10 = m.v 94 → m.v 238 ≤ m.v 21 → False := by
  intro e alt
  rw [perm102 m, perm136 m] at e
  rw [perm536 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2540 (m : Model) : m.v 11 = m.v 86 → m.v 174 ≤ m.v 29 → False := by
  intro e alt
  rw [perm103 m, perm126 m] at e
  rw [perm526 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2565 (m : Model) : m.v 14 = m.v 83 → m.outer 158 → m.v 38 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2567 (m : Model) : m.v 14 = m.v 83 → m.outer 158 → m.v 46 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm506 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2570 (m : Model) : m.v 14 = m.v 83 → ¬ m.outer 158 → m.v 159 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm723 m, perm706 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2600 (m : Model) : m.v 46 = m.v 157 → m.v 55 = m.v 159 → False := by
  intro e e₂
  rw [perm506 m, perm523 m] at e
  rw [perm706 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2604 (m : Model) : m.v 10 = m.v 95 → m.v 239 ≤ m.v 21 → False := by
  intro e alt
  rw [perm102 m, perm137 m] at e
  rw [perm537 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2609 (m : Model) : m.v 20 = m.v 231 → m.v 239 ≤ m.v 21 → False := by
  intro e alt
  rw [perm402 m, perm437 m] at e
  rw [perm537 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2630 (m : Model) : m.v 11 = m.v 87 → m.v 175 ≤ m.v 29 → False := by
  intro e alt
  rw [perm103 m, perm127 m] at e
  rw [perm527 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2635 (m : Model) : m.v 28 = m.v 167 → m.v 175 ≤ m.v 29 → False := by
  intro e alt
  rw [perm403 m, perm427 m] at e
  rw [perm527 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2655 (m : Model) : m.v 15 = m.v 83 → m.outer 159 → m.v 39 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm107 m, perm123 m] at e
  rw [perm407 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2656 (m : Model) : m.v 15 = m.v 83 → ¬ m.outer 159 → m.v 156 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm107 m, perm123 m] at e
  rw [perm423 m, perm407 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2657 (m : Model) : m.v 15 = m.v 83 → m.outer 159 → m.v 47 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm107 m, perm123 m] at e
  rw [perm507 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2658 (m : Model) : m.v 15 = m.v 83 → ¬ m.outer 159 → m.v 157 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm107 m, perm123 m] at e
  rw [perm523 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2660 (m : Model) : m.v 15 = m.v 83 → ¬ m.outer 159 → m.v 158 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm107 m, perm123 m] at e
  rw [perm623 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2663 (m : Model) : m.v 39 = m.v 156 → m.outer 159 → m.v 83 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm407 m, perm423 m] at e
  rw [perm123 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2665 (m : Model) : m.v 39 = m.v 156 → m.outer 159 → m.v 47 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm407 m, perm423 m] at e
  rw [perm507 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2666 (m : Model) : m.v 39 = m.v 156 → ¬ m.outer 159 → m.v 157 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm407 m, perm423 m] at e
  rw [perm523 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2668 (m : Model) : m.v 39 = m.v 156 → ¬ m.outer 159 → m.v 158 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm407 m, perm423 m] at e
  rw [perm623 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2671 (m : Model) : m.v 47 = m.v 157 → m.outer 159 → m.v 83 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm507 m, perm523 m] at e
  rw [perm123 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2673 (m : Model) : m.v 47 = m.v 157 → m.outer 159 → m.v 156 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm507 m, perm523 m] at e
  rw [perm423 m, perm407 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2674 (m : Model) : m.v 47 = m.v 157 → ¬ m.outer 159 → m.v 39 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm507 m, perm523 m] at e
  rw [perm407 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2676 (m : Model) : m.v 47 = m.v 157 → ¬ m.outer 159 → m.v 158 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm507 m, perm523 m] at e
  rw [perm623 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2679 (m : Model) : m.v 55 = m.v 158 → m.outer 159 → m.v 83 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm607 m, perm623 m] at e
  rw [perm123 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2682 (m : Model) : m.v 55 = m.v 158 → ¬ m.outer 159 → m.v 39 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm607 m, perm623 m] at e
  rw [perm407 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2683 (m : Model) : m.v 55 = m.v 158 → m.outer 159 → m.v 157 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm607 m, perm623 m] at e
  rw [perm523 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2685 (m : Model) : m.v 15 = m.v 83 → m.v 39 = m.v 156 → False := by
  intro e e₂
  rw [perm107 m, perm123 m] at e
  rw [perm407 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2686 (m : Model) : m.v 15 = m.v 83 → m.v 47 = m.v 157 → False := by
  intro e e₂
  rw [perm107 m, perm123 m] at e
  rw [perm507 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2687 (m : Model) : m.v 15 = m.v 83 → m.v 55 = m.v 158 → False := by
  intro e e₂
  rw [perm107 m, perm123 m] at e
  rw [perm607 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2688 (m : Model) : m.v 39 = m.v 156 → m.v 47 = m.v 157 → False := by
  intro e e₂
  rw [perm407 m, perm423 m] at e
  rw [perm507 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2689 (m : Model) : m.v 39 = m.v 156 → m.v 55 = m.v 158 → False := by
  intro e e₂
  rw [perm407 m, perm423 m] at e
  rw [perm607 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2690 (m : Model) : m.v 47 = m.v 157 → m.v 55 = m.v 158 → False := by
  intro e e₂
  rw [perm507 m, perm523 m] at e
  rw [perm607 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2693 (m : Model) : m.v 10 = m.v 101 → m.v 229 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm145 m] at e
  rw [perm345 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c2700 (m : Model) : m.v 19 = m.v 229 → m.v 303 ≤ m.v 23 → False := by
  intro e alt
  rw [perm302 m, perm345 m] at e
  rw [perm745 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c2719 (m : Model) : m.v 12 = m.v 85 → m.v 157 ≤ m.v 28 → False := by
  intro e alt
  rw [perm104 m, perm125 m] at e
  rw [perm325 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c2726 (m : Model) : m.v 28 = m.v 157 → m.v 175 ≤ m.v 39 → False := by
  intro e alt
  rw [perm304 m, perm325 m] at e
  rw [perm725 m, perm704 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c2746 (m : Model) : m.v 13 = m.v 84 → ¬ m.outer 165 → m.v 156 ≤ m.v 29 → False := by
  intro e p alt
  rw [perm105 m, perm124 m] at e
  rw [perm324 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2749 (m : Model) : m.v 13 = m.v 84 → m.outer 165 → m.v 47 ≤ m.v 167 → False := by
  intro e p alt
  rw [perm105 m, perm124 m] at e
  rw [perm705 m, perm724 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2753 (m : Model) : m.v 29 = m.v 156 → m.outer 165 → m.v 84 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2758 (m : Model) : m.v 29 = m.v 156 → ¬ m.outer 165 → m.v 167 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm724 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2775 (m : Model) : m.v 13 = m.v 84 → m.v 29 = m.v 156 → False := by
  intro e e₂
  rw [perm105 m, perm124 m] at e
  rw [perm305 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2783 (m : Model) : m.v 10 = m.v 102 → m.v 230 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm146 m] at e
  rw [perm346 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c2809 (m : Model) : m.v 12 = m.v 86 → m.v 158 ≤ m.v 28 → False := by
  intro e alt
  rw [perm104 m, perm126 m] at e
  rw [perm326 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c2873 (m : Model) : m.v 10 = m.v 103 → m.v 231 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm147 m] at e
  rw [perm347 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c2899 (m : Model) : m.v 12 = m.v 87 → m.v 159 ≤ m.v 28 → False := by
  intro e alt
  rw [perm104 m, perm127 m] at e
  rw [perm327 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c2925 (m : Model) : m.v 15 = m.v 84 → m.outer 167 → m.v 31 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm107 m, perm124 m] at e
  rw [perm307 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2926 (m : Model) : m.v 15 = m.v 84 → ¬ m.outer 167 → m.v 156 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm107 m, perm124 m] at e
  rw [perm324 m, perm307 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt


end RectangularCircumradii.Signed.Eight
