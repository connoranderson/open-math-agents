import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c3543 (m : Model) : m.v 21 = m.v 84 → ¬ m.outer 101 → m.v 92 ≤ m.v 29 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm314 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3544 (m : Model) : m.v 21 = m.v 84 → m.outer 101 → m.v 46 ≤ m.v 102 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm605 m, perm614 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3545 (m : Model) : m.v 21 = m.v 84 → ¬ m.outer 101 → m.v 102 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm614 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3546 (m : Model) : m.v 21 = m.v 84 → m.outer 101 → m.v 47 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm705 m, perm714 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3547 (m : Model) : m.v 21 = m.v 84 → ¬ m.outer 101 → m.v 103 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm714 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3550 (m : Model) : m.v 29 = m.v 92 → m.outer 101 → m.v 84 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm214 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3553 (m : Model) : m.v 29 = m.v 92 → ¬ m.outer 101 → m.v 102 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm614 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3555 (m : Model) : m.v 29 = m.v 92 → ¬ m.outer 101 → m.v 103 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm714 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3572 (m : Model) : m.v 21 = m.v 84 → m.v 29 = m.v 92 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm305 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3573 (m : Model) : m.v 21 = m.v 84 → m.v 46 = m.v 102 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm605 m, perm614 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3580 (m : Model) : m.v 10 = m.v 166 → m.v 230 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm246 m] at e
  rw [perm346 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c3606 (m : Model) : m.v 20 = m.v 86 → m.v 94 ≤ m.v 28 → False := by
  intro e alt
  rw [perm204 m, perm216 m] at e
  rw [perm316 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c3607 (m : Model) : m.v 20 = m.v 86 → m.v 110 ≤ m.v 37 → False := by
  intro e alt
  rw [perm204 m, perm216 m] at e
  rw [perm516 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c3612 (m : Model) : m.v 28 = m.v 94 → m.v 110 ≤ m.v 37 → False := by
  intro e alt
  rw [perm304 m, perm316 m] at e
  rw [perm516 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c3632 (m : Model) : m.v 22 = m.v 84 → m.outer 102 → m.v 30 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm206 m, perm214 m] at e
  rw [perm306 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3635 (m : Model) : m.v 22 = m.v 84 → ¬ m.outer 102 → m.v 101 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm206 m, perm214 m] at e
  rw [perm514 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3640 (m : Model) : m.v 30 = m.v 92 → m.outer 102 → m.v 84 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm306 m, perm314 m] at e
  rw [perm214 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3643 (m : Model) : m.v 30 = m.v 92 → ¬ m.outer 102 → m.v 101 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm306 m, perm314 m] at e
  rw [perm514 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3662 (m : Model) : m.v 22 = m.v 84 → m.v 30 = m.v 92 → False := by
  intro e e₂
  rw [perm206 m, perm214 m] at e
  rw [perm306 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3670 (m : Model) : m.v 10 = m.v 167 → m.v 231 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm247 m] at e
  rw [perm347 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c3696 (m : Model) : m.v 20 = m.v 87 → m.v 95 ≤ m.v 28 → False := by
  intro e alt
  rw [perm204 m, perm217 m] at e
  rw [perm317 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c3760 (m : Model) : m.v 10 = m.v 174 → m.v 238 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm256 m] at e
  rw [perm356 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c3786 (m : Model) : m.v 21 = m.v 86 → m.v 94 ≤ m.v 29 → False := by
  intro e alt
  rw [perm205 m, perm216 m] at e
  rw [perm316 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c3793 (m : Model) : m.v 29 = m.v 94 → m.v 119 ≤ m.v 47 → False := by
  intro e alt
  rw [perm305 m, perm316 m] at e
  rw [perm716 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c3798 (m : Model) : m.v 37 = m.v 102 → m.v 119 ≤ m.v 47 → False := by
  intro e alt
  rw [perm405 m, perm416 m] at e
  rw [perm716 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c3876 (m : Model) : m.v 21 = m.v 87 → m.v 95 ≤ m.v 29 → False := by
  intro e alt
  rw [perm205 m, perm217 m] at e
  rw [perm317 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c4041 (m : Model) : m.v 22 = m.v 230 → m.v 21 ≤ m.v 229 → False := by
  intro e alt
  rw [perm602 m, perm634 m] at e
  rw [perm502 m, perm534 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4042 (m : Model) : m.v 22 = m.v 230 → m.v 231 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm634 m] at e
  rw [perm734 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4046 (m : Model) : m.v 23 = m.v 231 → m.v 21 ≤ m.v 229 → False := by
  intro e alt
  rw [perm702 m, perm734 m] at e
  rw [perm502 m, perm534 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4067 (m : Model) : m.v 30 = m.v 166 → m.v 29 ≤ m.v 165 → False := by
  intro e alt
  rw [perm603 m, perm624 m] at e
  rw [perm503 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4068 (m : Model) : m.v 30 = m.v 166 → m.v 167 ≤ m.v 31 → False := by
  intro e alt
  rw [perm603 m, perm624 m] at e
  rw [perm724 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4072 (m : Model) : m.v 31 = m.v 167 → m.v 29 ≤ m.v 165 → False := by
  intro e alt
  rw [perm703 m, perm724 m] at e
  rw [perm503 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4090 (m : Model) : m.v 37 = m.v 157 → m.outer 156 → m.v 83 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4093 (m : Model) : m.v 37 = m.v 157 → ¬ m.outer 156 → m.v 158 ≤ m.v 38 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm623 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4095 (m : Model) : m.v 37 = m.v 157 → ¬ m.outer 156 → m.v 159 ≤ m.v 39 → False := by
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

theorem c4100 (m : Model) : m.v 38 = m.v 158 → m.outer 156 → m.v 157 ≤ m.v 37 → False := by
  intro e p alt
  rw [perm604 m, perm623 m] at e
  rw [perm523 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4103 (m : Model) : m.v 38 = m.v 158 → ¬ m.outer 156 → m.v 159 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm604 m, perm623 m] at e
  rw [perm723 m, perm704 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4112 (m : Model) : m.v 12 = m.v 83 → m.v 37 = m.v 157 → False := by
  intro e e₂
  rw [perm104 m, perm123 m] at e
  rw [perm504 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4116 (m : Model) : m.v 37 = m.v 157 → m.v 39 = m.v 159 → False := by
  intro e e₂
  rw [perm504 m, perm523 m] at e
  rw [perm704 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4117 (m : Model) : m.v 38 = m.v 158 → m.v 39 = m.v 159 → False := by
  intro e e₂
  rw [perm604 m, perm623 m] at e
  rw [perm704 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4120 (m : Model) : m.v 10 = m.v 93 → m.v 229 ≤ m.v 20 → False := by
  intro e alt
  rw [perm102 m, perm135 m] at e
  rw [perm435 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4132 (m : Model) : m.v 22 = m.v 238 → m.v 239 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm635 m] at e
  rw [perm735 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4136 (m : Model) : m.v 23 = m.v 239 → m.v 20 ≤ m.v 229 → False := by
  intro e alt
  rw [perm702 m, perm735 m] at e
  rw [perm402 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4146 (m : Model) : m.v 11 = m.v 85 → m.v 165 ≤ m.v 28 → False := by
  intro e alt
  rw [perm103 m, perm125 m] at e
  rw [perm425 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4158 (m : Model) : m.v 30 = m.v 174 → m.v 175 ≤ m.v 31 → False := by
  intro e alt
  rw [perm603 m, perm625 m] at e
  rw [perm725 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4162 (m : Model) : m.v 31 = m.v 175 → m.v 28 ≤ m.v 165 → False := by
  intro e alt
  rw [perm703 m, perm725 m] at e
  rw [perm403 m, perm425 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4172 (m : Model) : m.v 13 = m.v 83 → m.outer 157 → m.v 37 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4175 (m : Model) : m.v 13 = m.v 83 → ¬ m.outer 157 → m.v 158 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm623 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4177 (m : Model) : m.v 13 = m.v 83 → ¬ m.outer 157 → m.v 159 ≤ m.v 47 → False := by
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

theorem c4180 (m : Model) : m.v 37 = m.v 156 → m.outer 157 → m.v 83 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4183 (m : Model) : m.v 37 = m.v 156 → ¬ m.outer 157 → m.v 158 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm623 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4185 (m : Model) : m.v 37 = m.v 156 → ¬ m.outer 157 → m.v 159 ≤ m.v 47 → False := by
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

theorem c4202 (m : Model) : m.v 13 = m.v 83 → m.v 37 = m.v 156 → False := by
  intro e e₂
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4203 (m : Model) : m.v 13 = m.v 83 → m.v 46 = m.v 158 → False := by
  intro e e₂
  rw [perm105 m, perm123 m] at e
  rw [perm605 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4210 (m : Model) : m.v 10 = m.v 94 → m.v 230 ≤ m.v 20 → False := by
  intro e alt
  rw [perm102 m, perm136 m] at e
  rw [perm436 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4211 (m : Model) : m.v 10 = m.v 94 → m.v 238 ≤ m.v 21 → False := by
  intro e alt
  rw [perm102 m, perm136 m] at e
  rw [perm536 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4236 (m : Model) : m.v 11 = m.v 86 → m.v 166 ≤ m.v 28 → False := by
  intro e alt
  rw [perm103 m, perm126 m] at e
  rw [perm426 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4237 (m : Model) : m.v 11 = m.v 86 → m.v 174 ≤ m.v 29 → False := by
  intro e alt
  rw [perm103 m, perm126 m] at e
  rw [perm526 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4262 (m : Model) : m.v 14 = m.v 83 → m.outer 158 → m.v 38 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4265 (m : Model) : m.v 14 = m.v 83 → ¬ m.outer 158 → m.v 157 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm523 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4267 (m : Model) : m.v 14 = m.v 83 → ¬ m.outer 158 → m.v 159 ≤ m.v 55 → False := by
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

theorem c4292 (m : Model) : m.v 14 = m.v 83 → m.v 38 = m.v 156 → False := by
  intro e e₂
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4300 (m : Model) : m.v 10 = m.v 95 → m.v 231 ≤ m.v 20 → False := by
  intro e alt
  rw [perm102 m, perm137 m] at e
  rw [perm437 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4311 (m : Model) : m.v 21 = m.v 239 → m.v 20 ≤ m.v 231 → False := by
  intro e alt
  rw [perm502 m, perm537 m] at e
  rw [perm402 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4326 (m : Model) : m.v 11 = m.v 87 → m.v 167 ≤ m.v 28 → False := by
  intro e alt
  rw [perm103 m, perm127 m] at e
  rw [perm427 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4337 (m : Model) : m.v 29 = m.v 175 → m.v 28 ≤ m.v 167 → False := by
  intro e alt
  rw [perm503 m, perm527 m] at e
  rw [perm403 m, perm427 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4382 (m : Model) : m.v 15 = m.v 83 → m.v 39 = m.v 156 → False := by
  intro e e₂
  rw [perm107 m, perm123 m] at e
  rw [perm407 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4390 (m : Model) : m.v 10 = m.v 101 → m.v 229 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm145 m] at e
  rw [perm345 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4416 (m : Model) : m.v 12 = m.v 85 → m.v 157 ≤ m.v 28 → False := by
  intro e alt
  rw [perm104 m, perm125 m] at e
  rw [perm325 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4450 (m : Model) : m.v 29 = m.v 156 → m.outer 165 → m.v 84 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt


end RectangularCircumradii.Signed.GPEight
