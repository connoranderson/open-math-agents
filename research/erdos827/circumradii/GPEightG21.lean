import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c5592 (m : Model) : m.v 21 = m.v 167 → m.v 231 ≤ m.v 29 → False := by
  intro e alt
  rw [perm205 m, perm247 m] at e
  rw [perm347 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5628 (m : Model) : m.v 31 = m.v 229 → m.outer 303 → m.v 101 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm307 m, perm345 m] at e
  rw [perm145 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5630 (m : Model) : m.v 31 = m.v 229 → m.outer 303 → m.v 165 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm307 m, perm345 m] at e
  rw [perm245 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5633 (m : Model) : m.v 31 = m.v 229 → ¬ m.outer 303 → m.v 302 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm307 m, perm345 m] at e
  rw [perm645 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5643 (m : Model) : m.v 15 = m.v 101 → m.v 31 = m.v 229 → False := by
  intro e e₂
  rw [perm107 m, perm145 m] at e
  rw [perm307 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5645 (m : Model) : m.v 23 = m.v 165 → m.v 31 = m.v 229 → False := by
  intro e e₂
  rw [perm207 m, perm245 m] at e
  rw [perm307 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5646 (m : Model) : m.v 23 = m.v 165 → m.v 55 = m.v 302 → False := by
  intro e e₂
  rw [perm207 m, perm245 m] at e
  rw [perm607 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5647 (m : Model) : m.v 31 = m.v 229 → m.v 55 = m.v 302 → False := by
  intro e e₂
  rw [perm307 m, perm345 m] at e
  rw [perm607 m, perm645 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5667 (m : Model) : m.v 37 = m.v 375 → m.v 28 ≤ m.v 247 → False := by
  intro e alt
  rw [perm504 m, perm567 m] at e
  rw [perm304 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c5757 (m : Model) : m.v 37 = m.v 311 → m.v 29 ≤ m.v 247 → False := by
  intro e alt
  rw [perm405 m, perm467 m] at e
  rw [perm305 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c5783 (m : Model) : m.v 38 = m.v 303 → m.v 30 ≤ m.v 239 → False := by
  intro e alt
  rw [perm406 m, perm457 m] at e
  rw [perm306 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c5836 (m : Model) : m.v 85 = m.v 229 → m.v 230 ≤ m.v 86 → False := by
  intro e alt
  rw [perm512 m, perm534 m] at e
  rw [perm634 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c5847 (m : Model) : m.v 87 = m.v 231 → m.v 86 ≤ m.v 230 → False := by
  intro e alt
  rw [perm712 m, perm734 m] at e
  rw [perm612 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c5862 (m : Model) : m.v 93 = m.v 165 → m.v 166 ≤ m.v 94 → False := by
  intro e alt
  rw [perm513 m, perm524 m] at e
  rw [perm624 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c5873 (m : Model) : m.v 95 = m.v 167 → m.v 94 ≤ m.v 166 → False := by
  intro e alt
  rw [perm713 m, perm724 m] at e
  rw [perm613 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c5915 (m : Model) : m.v 101 = m.v 157 → m.v 102 = m.v 158 → False := by
  intro e e₂
  rw [perm514 m, perm523 m] at e
  rw [perm614 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5916 (m : Model) : m.v 101 = m.v 157 → m.v 103 = m.v 159 → False := by
  intro e e₂
  rw [perm514 m, perm523 m] at e
  rw [perm714 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5922 (m : Model) : m.v 10 = m.v 29 → m.v 239 ≤ m.v 87 → False := by
  intro e alt
  rw [perm012 m, perm035 m] at e
  rw [perm735 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c5926 (m : Model) : m.v 84 = m.v 229 → m.v 238 ≤ m.v 86 → False := by
  intro e alt
  rw [perm412 m, perm435 m] at e
  rw [perm635 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c5927 (m : Model) : m.v 84 = m.v 229 → m.v 239 ≤ m.v 87 → False := by
  intro e alt
  rw [perm412 m, perm435 m] at e
  rw [perm735 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c5948 (m : Model) : m.v 11 = m.v 21 → m.v 175 ≤ m.v 95 → False := by
  intro e alt
  rw [perm013 m, perm025 m] at e
  rw [perm725 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c5952 (m : Model) : m.v 92 = m.v 165 → m.v 174 ≤ m.v 94 → False := by
  intro e alt
  rw [perm413 m, perm425 m] at e
  rw [perm625 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c5953 (m : Model) : m.v 92 = m.v 165 → m.v 175 ≤ m.v 95 → False := by
  intro e alt
  rw [perm413 m, perm425 m] at e
  rw [perm725 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c5972 (m : Model) : m.v 13 = m.v 19 → m.outer 669 → m.v 101 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5973 (m : Model) : m.v 13 = m.v 19 → ¬ m.outer 669 → m.v 156 ≤ m.v 101 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm423 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5974 (m : Model) : m.v 13 = m.v 19 → m.outer 669 → m.v 110 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm615 m, perm623 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5976 (m : Model) : m.v 13 = m.v 19 → m.outer 669 → m.v 111 ≤ m.v 159 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm715 m, perm723 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5977 (m : Model) : m.v 13 = m.v 19 → ¬ m.outer 669 → m.v 159 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm723 m, perm715 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6002 (m : Model) : m.v 13 = m.v 19 → m.v 101 = m.v 156 → False := by
  intro e e₂
  rw [perm015 m, perm023 m] at e
  rw [perm415 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6011 (m : Model) : m.v 10 = m.v 30 → m.v 238 ≤ m.v 85 → False := by
  intro e alt
  rw [perm012 m, perm036 m] at e
  rw [perm536 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c6016 (m : Model) : m.v 84 = m.v 230 → m.v 238 ≤ m.v 85 → False := by
  intro e alt
  rw [perm412 m, perm436 m] at e
  rw [perm536 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c6037 (m : Model) : m.v 11 = m.v 22 → m.v 174 ≤ m.v 93 → False := by
  intro e alt
  rw [perm013 m, perm026 m] at e
  rw [perm526 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c6042 (m : Model) : m.v 92 = m.v 166 → m.v 174 ≤ m.v 93 → False := by
  intro e alt
  rw [perm413 m, perm426 m] at e
  rw [perm526 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c6053 (m : Model) : m.v 95 = m.v 183 → m.v 93 ≤ m.v 174 → False := by
  intro e alt
  rw [perm713 m, perm726 m] at e
  rw [perm513 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c6062 (m : Model) : m.v 14 = m.v 19 → m.outer 670 → m.v 102 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm016 m, perm023 m] at e
  rw [perm416 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6065 (m : Model) : m.v 14 = m.v 19 → ¬ m.outer 670 → m.v 157 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm016 m, perm023 m] at e
  rw [perm523 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6067 (m : Model) : m.v 14 = m.v 19 → ¬ m.outer 670 → m.v 159 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm016 m, perm023 m] at e
  rw [perm723 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6100 (m : Model) : m.v 10 = m.v 31 → m.v 231 ≤ m.v 84 → False := by
  intro e alt
  rw [perm012 m, perm037 m] at e
  rw [perm437 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c6101 (m : Model) : m.v 10 = m.v 31 → m.v 239 ≤ m.v 85 → False := by
  intro e alt
  rw [perm012 m, perm037 m] at e
  rw [perm537 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c6127 (m : Model) : m.v 11 = m.v 23 → m.v 175 ≤ m.v 93 → False := by
  intro e alt
  rw [perm013 m, perm027 m] at e
  rw [perm527 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c6196 (m : Model) : m.v 83 = m.v 229 → m.v 302 ≤ m.v 86 → False := by
  intro e alt
  rw [perm312 m, perm345 m] at e
  rw [perm645 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c6222 (m : Model) : m.v 92 = m.v 157 → m.v 174 ≤ m.v 102 → False := by
  intro e alt
  rw [perm314 m, perm325 m] at e
  rw [perm625 m, perm614 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c6242 (m : Model) : m.v 13 = m.v 20 → m.outer 677 → m.v 93 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6245 (m : Model) : m.v 13 = m.v 20 → ¬ m.outer 677 → m.v 166 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm624 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6247 (m : Model) : m.v 13 = m.v 20 → ¬ m.outer 677 → m.v 167 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm724 m, perm715 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6250 (m : Model) : m.v 93 = m.v 156 → m.outer 677 → m.v 20 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm315 m, perm324 m] at e
  rw [perm024 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6255 (m : Model) : m.v 93 = m.v 156 → ¬ m.outer 677 → m.v 167 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm315 m, perm324 m] at e
  rw [perm724 m, perm715 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6272 (m : Model) : m.v 13 = m.v 20 → m.v 93 = m.v 156 → False := by
  intro e e₂
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6286 (m : Model) : m.v 83 = m.v 230 → m.v 302 ≤ m.v 85 → False := by
  intro e alt
  rw [perm312 m, perm346 m] at e
  rw [perm546 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c6312 (m : Model) : m.v 92 = m.v 158 → m.v 174 ≤ m.v 101 → False := by
  intro e alt
  rw [perm314 m, perm326 m] at e
  rw [perm526 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c6323 (m : Model) : m.v 103 = m.v 183 → m.v 101 ≤ m.v 174 → False := by
  intro e alt
  rw [perm714 m, perm726 m] at e
  rw [perm514 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c6332 (m : Model) : m.v 14 = m.v 20 → m.outer 678 → m.v 94 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm016 m, perm024 m] at e
  rw [perm316 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c6335 (m : Model) : m.v 14 = m.v 20 → ¬ m.outer 678 → m.v 165 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm016 m, perm024 m] at e
  rw [perm524 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6370 (m : Model) : m.v 10 = m.v 39 → m.v 231 ≤ m.v 83 → False := by
  intro e alt
  rw [perm012 m, perm047 m] at e
  rw [perm347 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c6396 (m : Model) : m.v 12 = m.v 23 → m.v 159 ≤ m.v 92 → False := by
  intro e alt
  rw [perm014 m, perm027 m] at e
  rw [perm327 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c6413 (m : Model) : m.v 102 = m.v 183 → m.v 101 ≤ m.v 175 → False := by
  intro e alt
  rw [perm614 m, perm627 m] at e
  rw [perm514 m, perm527 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c6651 (m : Model) : m.v 84 = m.v 311 → m.v 83 ≤ m.v 247 → False := by
  intro e alt
  rw [perm412 m, perm467 m] at e
  rw [perm312 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 6)
  · exact alt

theorem c6671 (m : Model) : m.v 94 = m.v 159 → m.v 14 ≤ m.v 23 → False := by
  intro e alt
  rw [perm316 m, perm327 m] at e
  rw [perm016 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 2)
  · exact alt

theorem c6676 (m : Model) : m.v 102 = m.v 167 → m.v 14 ≤ m.v 23 → False := by
  intro e alt
  rw [perm416 m, perm427 m] at e
  rw [perm016 m, perm027 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 2)
  · exact alt

theorem c6677 (m : Model) : m.v 102 = m.v 167 → m.v 94 ≤ m.v 159 → False := by
  intro e alt
  rw [perm416 m, perm427 m] at e
  rw [perm316 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 2)
  · exact alt

theorem c6736 (m : Model) : m.v 83 = m.v 165 → m.v 302 ≤ m.v 94 → False := by
  intro e alt
  rw [perm213 m, perm245 m] at e
  rw [perm645 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6747 (m : Model) : m.v 95 = m.v 303 → m.v 94 ≤ m.v 302 → False := by
  intro e alt
  rw [perm713 m, perm745 m] at e
  rw [perm613 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c6762 (m : Model) : m.v 84 = m.v 157 → m.v 238 ≤ m.v 102 → False := by
  intro e alt
  rw [perm214 m, perm235 m] at e
  rw [perm635 m, perm614 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6773 (m : Model) : m.v 103 = m.v 239 → m.v 102 ≤ m.v 238 → False := by
  intro e alt
  rw [perm714 m, perm735 m] at e
  rw [perm614 m, perm635 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c6806 (m : Model) : m.v 111 = m.v 231 → m.outer 741 → m.v 28 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm715 m, perm734 m] at e
  rw [perm034 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6808 (m : Model) : m.v 111 = m.v 231 → m.outer 741 → m.v 156 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm715 m, perm734 m] at e
  rw [perm234 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6811 (m : Model) : m.v 111 = m.v 231 → ¬ m.outer 741 → m.v 110 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm715 m, perm734 m] at e
  rw [perm615 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6814 (m : Model) : m.v 13 = m.v 28 → m.v 111 = m.v 231 → False := by
  intro e e₂
  rw [perm015 m, perm034 m] at e
  rw [perm715 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6816 (m : Model) : m.v 85 = m.v 156 → m.v 111 = m.v 231 → False := by
  intro e e₂
  rw [perm215 m, perm234 m] at e
  rw [perm715 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6817 (m : Model) : m.v 110 = m.v 230 → m.v 111 = m.v 231 → False := by
  intro e e₂
  rw [perm615 m, perm634 m] at e
  rw [perm715 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)


end RectangularCircumradii.Signed.GPEight
