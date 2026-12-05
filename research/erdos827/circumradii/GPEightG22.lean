import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c6826 (m : Model) : m.v 83 = m.v 166 → m.v 302 ≤ m.v 93 → False := by
  intro e alt
  rw [perm213 m, perm246 m] at e
  rw [perm546 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6837 (m : Model) : m.v 95 = m.v 311 → m.v 93 ≤ m.v 302 → False := by
  intro e alt
  rw [perm713 m, perm746 m] at e
  rw [perm513 m, perm546 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6852 (m : Model) : m.v 84 = m.v 158 → m.v 238 ≤ m.v 101 → False := by
  intro e alt
  rw [perm214 m, perm236 m] at e
  rw [perm536 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6863 (m : Model) : m.v 103 = m.v 247 → m.v 101 ≤ m.v 238 → False := by
  intro e alt
  rw [perm714 m, perm736 m] at e
  rw [perm514 m, perm536 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6927 (m : Model) : m.v 94 = m.v 311 → m.v 93 ≤ m.v 303 → False := by
  intro e alt
  rw [perm613 m, perm647 m] at e
  rw [perm513 m, perm547 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6936 (m : Model) : m.v 12 = m.v 31 → m.v 159 ≤ m.v 84 → False := by
  intro e alt
  rw [perm014 m, perm037 m] at e
  rw [perm237 m, perm214 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6953 (m : Model) : m.v 102 = m.v 247 → m.v 101 ≤ m.v 239 → False := by
  intro e alt
  rw [perm614 m, perm637 m] at e
  rw [perm514 m, perm537 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c7017 (m : Model) : m.v 95 = m.v 375 → m.v 92 ≤ m.v 302 → False := by
  intro e alt
  rw [perm713 m, perm756 m] at e
  rw [perm413 m, perm456 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c7043 (m : Model) : m.v 111 = m.v 247 → m.v 101 ≤ m.v 230 → False := by
  intro e alt
  rw [perm715 m, perm736 m] at e
  rw [perm415 m, perm436 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c7076 (m : Model) : m.v 119 = m.v 239 → m.outer 750 → m.v 29 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm716 m, perm735 m] at e
  rw [perm035 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7081 (m : Model) : m.v 119 = m.v 239 → ¬ m.outer 750 → m.v 102 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm716 m, perm735 m] at e
  rw [perm416 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7107 (m : Model) : m.v 94 = m.v 375 → m.v 92 ≤ m.v 303 → False := by
  intro e alt
  rw [perm613 m, perm657 m] at e
  rw [perm413 m, perm457 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c7133 (m : Model) : m.v 110 = m.v 247 → m.v 101 ≤ m.v 231 → False := by
  intro e alt
  rw [perm615 m, perm637 m] at e
  rw [perm415 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c7191 (m : Model) : m.v 92 = m.v 311 → m.v 83 ≤ m.v 183 → False := by
  intro e alt
  rw [perm413 m, perm467 m] at e
  rw [perm213 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c7197 (m : Model) : m.v 93 = m.v 375 → m.v 92 ≤ m.v 311 → False := by
  intro e alt
  rw [perm513 m, perm567 m] at e
  rw [perm413 m, perm467 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c7212 (m : Model) : m.v 86 = m.v 159 → m.v 231 ≤ m.v 102 → False := by
  intro e alt
  rw [perm216 m, perm237 m] at e
  rw [perm437 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c7338 (m : Model) : m.v 94 = m.v 229 → m.outer 814 → m.v 37 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm316 m, perm345 m] at e
  rw [perm045 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7343 (m : Model) : m.v 94 = m.v 229 → ¬ m.outer 814 → m.v 303 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm316 m, perm345 m] at e
  rw [perm745 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7346 (m : Model) : m.v 119 = m.v 303 → m.outer 814 → m.v 37 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm716 m, perm745 m] at e
  rw [perm045 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7351 (m : Model) : m.v 119 = m.v 303 → ¬ m.outer 814 → m.v 94 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm716 m, perm745 m] at e
  rw [perm316 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7357 (m : Model) : m.v 94 = m.v 229 → m.v 119 = m.v 303 → False := by
  intro e e₂
  rw [perm316 m, perm345 m] at e
  rw [perm716 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 7) (one_anchor (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7428 (m : Model) : m.v 95 = m.v 229 → m.outer 815 → m.v 37 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm317 m, perm345 m] at e
  rw [perm045 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7433 (m : Model) : m.v 95 = m.v 229 → ¬ m.outer 815 → m.v 302 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm317 m, perm345 m] at e
  rw [perm645 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7436 (m : Model) : m.v 119 = m.v 302 → m.outer 815 → m.v 37 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm617 m, perm645 m] at e
  rw [perm045 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7441 (m : Model) : m.v 119 = m.v 302 → ¬ m.outer 815 → m.v 95 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm617 m, perm645 m] at e
  rw [perm317 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7447 (m : Model) : m.v 95 = m.v 229 → m.v 119 = m.v 302 → False := by
  intro e e₂
  rw [perm317 m, perm345 m] at e
  rw [perm617 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7461 (m : Model) : m.v 92 = m.v 247 → m.v 84 ≤ m.v 183 → False := by
  intro e alt
  rw [perm314 m, perm367 m] at e
  rw [perm214 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c7482 (m : Model) : m.v 86 = m.v 167 → m.v 231 ≤ m.v 94 → False := by
  intro e alt
  rw [perm216 m, perm247 m] at e
  rw [perm347 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c7526 (m : Model) : m.v 111 = m.v 302 → m.outer 823 → m.v 38 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm517 m, perm546 m] at e
  rw [perm046 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7531 (m : Model) : m.v 111 = m.v 302 → ¬ m.outer 823 → m.v 95 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm517 m, perm546 m] at e
  rw [perm317 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7616 (m : Model) : m.v 103 = m.v 302 → m.outer 887 → m.v 46 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm417 m, perm456 m] at e
  rw [perm056 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7621 (m : Model) : m.v 103 = m.v 302 → ¬ m.outer 887 → m.v 95 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm417 m, perm456 m] at e
  rw [perm317 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7636 (m : Model) : m.v 83 = m.v 101 → m.v 302 ≤ m.v 158 → False := by
  intro e alt
  rw [perm123 m, perm145 m] at e
  rw [perm645 m, perm623 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c7647 (m : Model) : m.v 159 = m.v 303 → m.v 158 ≤ m.v 302 → False := by
  intro e alt
  rw [perm723 m, perm745 m] at e
  rw [perm623 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c7662 (m : Model) : m.v 84 = m.v 93 → m.v 238 ≤ m.v 166 → False := by
  intro e alt
  rw [perm124 m, perm135 m] at e
  rw [perm635 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c7673 (m : Model) : m.v 167 = m.v 239 → m.v 166 ≤ m.v 238 → False := by
  intro e alt
  rw [perm724 m, perm735 m] at e
  rw [perm624 m, perm635 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c7682 (m : Model) : m.v 21 = m.v 28 → m.outer 1253 → m.v 85 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7683 (m : Model) : m.v 21 = m.v 28 → ¬ m.outer 1253 → m.v 92 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm134 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7684 (m : Model) : m.v 21 = m.v 28 → m.outer 1253 → m.v 174 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm625 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7685 (m : Model) : m.v 21 = m.v 28 → ¬ m.outer 1253 → m.v 230 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm634 m, perm625 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7686 (m : Model) : m.v 21 = m.v 28 → m.outer 1253 → m.v 175 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm725 m, perm734 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7687 (m : Model) : m.v 21 = m.v 28 → ¬ m.outer 1253 → m.v 231 ≤ m.v 175 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm734 m, perm725 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7698 (m : Model) : m.v 174 = m.v 230 → m.outer 1253 → m.v 28 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm625 m, perm634 m] at e
  rw [perm034 m, perm025 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7703 (m : Model) : m.v 174 = m.v 230 → ¬ m.outer 1253 → m.v 231 ≤ m.v 175 → False := by
  intro e p alt
  rw [perm625 m, perm634 m] at e
  rw [perm734 m, perm725 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7706 (m : Model) : m.v 175 = m.v 231 → m.outer 1253 → m.v 28 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm725 m, perm734 m] at e
  rw [perm034 m, perm025 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7711 (m : Model) : m.v 175 = m.v 231 → ¬ m.outer 1253 → m.v 174 ≤ m.v 230 → False := by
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

theorem c7712 (m : Model) : m.v 21 = m.v 28 → m.v 85 = m.v 92 → False := by
  intro e e₂
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7714 (m : Model) : m.v 21 = m.v 28 → m.v 175 = m.v 231 → False := by
  intro e e₂
  rw [perm025 m, perm034 m] at e
  rw [perm725 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7716 (m : Model) : m.v 85 = m.v 92 → m.v 175 = m.v 231 → False := by
  intro e e₂
  rw [perm125 m, perm134 m] at e
  rw [perm725 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 7) (one_anchor (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7717 (m : Model) : m.v 174 = m.v 230 → m.v 175 = m.v 231 → False := by
  intro e e₂
  rw [perm625 m, perm634 m] at e
  rw [perm725 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7726 (m : Model) : m.v 83 = m.v 102 → m.v 302 ≤ m.v 157 → False := by
  intro e alt
  rw [perm123 m, perm146 m] at e
  rw [perm546 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c7752 (m : Model) : m.v 84 = m.v 94 → m.v 238 ≤ m.v 165 → False := by
  intro e alt
  rw [perm124 m, perm136 m] at e
  rw [perm536 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c7772 (m : Model) : m.v 22 = m.v 28 → m.outer 1254 → m.v 86 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm126 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7773 (m : Model) : m.v 22 = m.v 28 → ¬ m.outer 1254 → m.v 92 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm134 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7775 (m : Model) : m.v 22 = m.v 28 → ¬ m.outer 1254 → m.v 229 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm534 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7776 (m : Model) : m.v 22 = m.v 28 → m.outer 1254 → m.v 183 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm726 m, perm734 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7788 (m : Model) : m.v 174 = m.v 229 → m.outer 1254 → m.v 28 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm526 m, perm534 m] at e
  rw [perm034 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7793 (m : Model) : m.v 174 = m.v 229 → ¬ m.outer 1254 → m.v 231 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm526 m, perm534 m] at e
  rw [perm734 m, perm726 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7802 (m : Model) : m.v 22 = m.v 28 → m.v 86 = m.v 92 → False := by
  intro e e₂
  rw [perm026 m, perm034 m] at e
  rw [perm126 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7804 (m : Model) : m.v 22 = m.v 28 → m.v 183 = m.v 231 → False := by
  intro e e₂
  rw [perm026 m, perm034 m] at e
  rw [perm726 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7810 (m : Model) : m.v 19 = m.v 39 → m.v 103 ≤ m.v 83 → False := by
  intro e alt
  rw [perm023 m, perm047 m] at e
  rw [perm147 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c7862 (m : Model) : m.v 23 = m.v 28 → m.outer 1255 → m.v 87 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm027 m, perm034 m] at e
  rw [perm127 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7865 (m : Model) : m.v 23 = m.v 28 → ¬ m.outer 1255 → m.v 229 ≤ m.v 175 → False := by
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

theorem c7878 (m : Model) : m.v 175 = m.v 229 → m.outer 1255 → m.v 28 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm527 m, perm534 m] at e
  rw [perm034 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7883 (m : Model) : m.v 175 = m.v 229 → ¬ m.outer 1255 → m.v 230 ≤ m.v 183 → False := by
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

theorem c7893 (m : Model) : m.v 23 = m.v 28 → m.v 175 = m.v 229 → False := by
  intro e e₂
  rw [perm027 m, perm034 m] at e
  rw [perm527 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7897 (m : Model) : m.v 175 = m.v 229 → m.v 183 = m.v 230 → False := by
  intro e e₂
  rw [perm527 m, perm534 m] at e
  rw [perm627 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7900 (m : Model) : m.v 19 = m.v 46 → m.v 110 ≤ m.v 83 → False := by
  intro e alt
  rw [perm023 m, perm056 m] at e
  rw [perm156 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c7968 (m : Model) : m.v 166 = m.v 229 → m.outer 1262 → m.v 29 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm426 m, perm435 m] at e
  rw [perm035 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7973 (m : Model) : m.v 166 = m.v 229 → ¬ m.outer 1262 → m.v 239 ≤ m.v 183 → False := by
  intro e p alt
  rw [perm426 m, perm435 m] at e
  rw [perm735 m, perm726 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt


end RectangularCircumradii.Signed.GPEight
