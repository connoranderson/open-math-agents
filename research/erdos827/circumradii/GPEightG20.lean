import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4452 (m : Model) : m.v 29 = m.v 156 → m.outer 165 → m.v 46 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm605 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4453 (m : Model) : m.v 29 = m.v 156 → ¬ m.outer 165 → m.v 166 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm624 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4455 (m : Model) : m.v 29 = m.v 156 → ¬ m.outer 165 → m.v 167 ≤ m.v 47 → False := by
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

theorem c4458 (m : Model) : m.v 46 = m.v 166 → m.outer 165 → m.v 84 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm605 m, perm624 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4460 (m : Model) : m.v 46 = m.v 166 → m.outer 165 → m.v 156 ≤ m.v 29 → False := by
  intro e p alt
  rw [perm605 m, perm624 m] at e
  rw [perm324 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4463 (m : Model) : m.v 46 = m.v 166 → ¬ m.outer 165 → m.v 167 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm605 m, perm624 m] at e
  rw [perm724 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4466 (m : Model) : m.v 47 = m.v 167 → m.outer 165 → m.v 84 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm705 m, perm724 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4471 (m : Model) : m.v 47 = m.v 167 → ¬ m.outer 165 → m.v 46 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm705 m, perm724 m] at e
  rw [perm605 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4472 (m : Model) : m.v 13 = m.v 84 → m.v 29 = m.v 156 → False := by
  intro e e₂
  rw [perm105 m, perm124 m] at e
  rw [perm305 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4473 (m : Model) : m.v 13 = m.v 84 → m.v 46 = m.v 166 → False := by
  intro e e₂
  rw [perm105 m, perm124 m] at e
  rw [perm605 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4477 (m : Model) : m.v 46 = m.v 166 → m.v 47 = m.v 167 → False := by
  intro e e₂
  rw [perm605 m, perm624 m] at e
  rw [perm705 m, perm724 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4480 (m : Model) : m.v 10 = m.v 102 → m.v 230 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm146 m] at e
  rw [perm346 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4491 (m : Model) : m.v 21 = m.v 302 → m.v 19 ≤ m.v 230 → False := by
  intro e alt
  rw [perm502 m, perm546 m] at e
  rw [perm302 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4497 (m : Model) : m.v 23 = m.v 311 → m.v 21 ≤ m.v 302 → False := by
  intro e alt
  rw [perm702 m, perm746 m] at e
  rw [perm502 m, perm546 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4506 (m : Model) : m.v 12 = m.v 86 → m.v 158 ≤ m.v 28 → False := by
  intro e alt
  rw [perm104 m, perm126 m] at e
  rw [perm326 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4512 (m : Model) : m.v 28 = m.v 158 → m.v 174 ≤ m.v 37 → False := by
  intro e alt
  rw [perm304 m, perm326 m] at e
  rw [perm526 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4523 (m : Model) : m.v 39 = m.v 183 → m.v 37 ≤ m.v 174 → False := by
  intro e alt
  rw [perm704 m, perm726 m] at e
  rw [perm504 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4540 (m : Model) : m.v 30 = m.v 156 → m.outer 166 → m.v 84 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm306 m, perm324 m] at e
  rw [perm124 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4543 (m : Model) : m.v 30 = m.v 156 → ¬ m.outer 166 → m.v 165 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm306 m, perm324 m] at e
  rw [perm524 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4548 (m : Model) : m.v 46 = m.v 165 → m.outer 166 → m.v 84 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm506 m, perm524 m] at e
  rw [perm124 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4550 (m : Model) : m.v 46 = m.v 165 → m.outer 166 → m.v 156 ≤ m.v 30 → False := by
  intro e p alt
  rw [perm506 m, perm524 m] at e
  rw [perm324 m, perm306 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4553 (m : Model) : m.v 46 = m.v 165 → ¬ m.outer 166 → m.v 167 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm506 m, perm524 m] at e
  rw [perm724 m, perm706 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4570 (m : Model) : m.v 10 = m.v 103 → m.v 231 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm147 m] at e
  rw [perm347 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4596 (m : Model) : m.v 12 = m.v 87 → m.v 159 ≤ m.v 28 → False := by
  intro e alt
  rw [perm104 m, perm127 m] at e
  rw [perm327 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4660 (m : Model) : m.v 10 = m.v 110 → m.v 238 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm156 m] at e
  rw [perm356 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4671 (m : Model) : m.v 20 = m.v 302 → m.v 19 ≤ m.v 238 → False := by
  intro e alt
  rw [perm402 m, perm456 m] at e
  rw [perm302 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4686 (m : Model) : m.v 13 = m.v 86 → m.v 158 ≤ m.v 29 → False := by
  intro e alt
  rw [perm105 m, perm126 m] at e
  rw [perm326 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c4728 (m : Model) : m.v 38 = m.v 165 → m.outer 174 → m.v 85 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm406 m, perm425 m] at e
  rw [perm125 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4733 (m : Model) : m.v 38 = m.v 165 → ¬ m.outer 174 → m.v 175 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm406 m, perm425 m] at e
  rw [perm725 m, perm706 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4743 (m : Model) : m.v 14 = m.v 85 → m.v 38 = m.v 165 → False := by
  intro e e₂
  rw [perm106 m, perm125 m] at e
  rw [perm406 m, perm425 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4776 (m : Model) : m.v 13 = m.v 87 → m.v 159 ≤ m.v 29 → False := by
  intro e alt
  rw [perm105 m, perm127 m] at e
  rw [perm327 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c4930 (m : Model) : m.v 11 = m.v 101 → m.v 165 ≤ m.v 19 → False := by
  intro e alt
  rw [perm103 m, perm145 m] at e
  rw [perm245 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c4956 (m : Model) : m.v 12 = m.v 93 → m.v 157 ≤ m.v 20 → False := by
  intro e alt
  rw [perm104 m, perm135 m] at e
  rw [perm235 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c4990 (m : Model) : m.v 21 = m.v 156 → m.outer 229 → m.v 92 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm134 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4995 (m : Model) : m.v 21 = m.v 156 → ¬ m.outer 229 → m.v 231 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm734 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5006 (m : Model) : m.v 47 = m.v 231 → m.outer 229 → m.v 92 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm705 m, perm734 m] at e
  rw [perm134 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5011 (m : Model) : m.v 47 = m.v 231 → ¬ m.outer 229 → m.v 46 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm705 m, perm734 m] at e
  rw [perm605 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5020 (m : Model) : m.v 11 = m.v 102 → m.v 166 ≤ m.v 19 → False := by
  intro e alt
  rw [perm103 m, perm146 m] at e
  rw [perm246 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5037 (m : Model) : m.v 31 = m.v 311 → m.v 29 ≤ m.v 302 → False := by
  intro e alt
  rw [perm703 m, perm746 m] at e
  rw [perm503 m, perm546 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5046 (m : Model) : m.v 12 = m.v 94 → m.v 158 ≤ m.v 20 → False := by
  intro e alt
  rw [perm104 m, perm136 m] at e
  rw [perm236 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5063 (m : Model) : m.v 39 = m.v 247 → m.v 37 ≤ m.v 238 → False := by
  intro e alt
  rw [perm704 m, perm736 m] at e
  rw [perm504 m, perm536 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5080 (m : Model) : m.v 22 = m.v 156 → m.outer 230 → m.v 92 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm206 m, perm234 m] at e
  rw [perm134 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5083 (m : Model) : m.v 22 = m.v 156 → ¬ m.outer 230 → m.v 229 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm206 m, perm234 m] at e
  rw [perm534 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5110 (m : Model) : m.v 11 = m.v 103 → m.v 167 ≤ m.v 19 → False := by
  intro e alt
  rw [perm103 m, perm147 m] at e
  rw [perm247 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5127 (m : Model) : m.v 30 = m.v 311 → m.v 29 ≤ m.v 303 → False := by
  intro e alt
  rw [perm603 m, perm647 m] at e
  rw [perm503 m, perm547 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5136 (m : Model) : m.v 12 = m.v 95 → m.v 159 ≤ m.v 20 → False := by
  intro e alt
  rw [perm104 m, perm137 m] at e
  rw [perm237 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5141 (m : Model) : m.v 20 = m.v 159 → m.v 12 ≤ m.v 95 → False := by
  intro e alt
  rw [perm204 m, perm237 m] at e
  rw [perm104 m, perm137 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5153 (m : Model) : m.v 38 = m.v 247 → m.v 37 ≤ m.v 239 → False := by
  intro e alt
  rw [perm604 m, perm637 m] at e
  rw [perm504 m, perm537 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5178 (m : Model) : m.v 47 = m.v 229 → m.outer 231 → m.v 92 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm507 m, perm534 m] at e
  rw [perm134 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5183 (m : Model) : m.v 47 = m.v 229 → ¬ m.outer 231 → m.v 230 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm507 m, perm534 m] at e
  rw [perm634 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5197 (m : Model) : m.v 47 = m.v 229 → m.v 55 = m.v 230 → False := by
  intro e e₂
  rw [perm507 m, perm534 m] at e
  rw [perm607 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5200 (m : Model) : m.v 11 = m.v 110 → m.v 174 ≤ m.v 19 → False := by
  intro e alt
  rw [perm103 m, perm156 m] at e
  rw [perm256 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5217 (m : Model) : m.v 31 = m.v 375 → m.v 28 ≤ m.v 302 → False := by
  intro e alt
  rw [perm703 m, perm756 m] at e
  rw [perm403 m, perm456 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5243 (m : Model) : m.v 47 = m.v 247 → m.v 37 ≤ m.v 230 → False := by
  intro e alt
  rw [perm705 m, perm736 m] at e
  rw [perm405 m, perm436 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5301 (m : Model) : m.v 28 = m.v 303 → m.v 19 ≤ m.v 175 → False := by
  intro e alt
  rw [perm403 m, perm457 m] at e
  rw [perm203 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5307 (m : Model) : m.v 30 = m.v 375 → m.v 28 ≤ m.v 303 → False := by
  intro e alt
  rw [perm603 m, perm657 m] at e
  rw [perm403 m, perm457 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5327 (m : Model) : m.v 37 = m.v 231 → m.v 21 ≤ m.v 159 → False := by
  intro e alt
  rw [perm405 m, perm437 m] at e
  rw [perm205 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5333 (m : Model) : m.v 46 = m.v 247 → m.v 37 ≤ m.v 231 → False := by
  intro e alt
  rw [perm605 m, perm637 m] at e
  rw [perm405 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5358 (m : Model) : m.v 39 = m.v 229 → m.outer 239 → m.v 93 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm407 m, perm435 m] at e
  rw [perm135 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5359 (m : Model) : m.v 39 = m.v 229 → ¬ m.outer 239 → m.v 15 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm407 m, perm435 m] at e
  rw [perm107 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5360 (m : Model) : m.v 39 = m.v 229 → m.outer 239 → m.v 157 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm407 m, perm435 m] at e
  rw [perm235 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5363 (m : Model) : m.v 39 = m.v 229 → ¬ m.outer 239 → m.v 238 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm407 m, perm435 m] at e
  rw [perm635 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5377 (m : Model) : m.v 39 = m.v 229 → m.v 55 = m.v 238 → False := by
  intro e e₂
  rw [perm407 m, perm435 m] at e
  rw [perm607 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5450 (m : Model) : m.v 39 = m.v 230 → m.outer 247 → m.v 158 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm407 m, perm436 m] at e
  rw [perm236 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5453 (m : Model) : m.v 39 = m.v 230 → ¬ m.outer 247 → m.v 238 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm407 m, perm436 m] at e
  rw [perm536 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5470 (m : Model) : m.v 12 = m.v 110 → m.v 174 ≤ m.v 20 → False := by
  intro e alt
  rw [perm104 m, perm156 m] at e
  rw [perm256 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5548 (m : Model) : m.v 55 = m.v 303 → m.outer 302 → m.v 165 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm706 m, perm745 m] at e
  rw [perm245 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5551 (m : Model) : m.v 55 = m.v 303 → ¬ m.outer 302 → m.v 30 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm706 m, perm745 m] at e
  rw [perm306 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5566 (m : Model) : m.v 20 = m.v 175 → m.v 239 ≤ m.v 28 → False := by
  intro e alt
  rw [perm204 m, perm257 m] at e
  rw [perm357 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5571 (m : Model) : m.v 28 = m.v 239 → m.v 20 ≤ m.v 175 → False := by
  intro e alt
  rw [perm304 m, perm357 m] at e
  rw [perm204 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt


end RectangularCircumradii.Signed.GPEight
