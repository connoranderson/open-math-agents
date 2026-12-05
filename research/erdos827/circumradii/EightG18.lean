import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c5404 (m : Model) : m.v 92 = m.v 303 → m.v 83 ≤ m.v 175 → False := by
  intro e alt
  rw [perm413 m, perm457 m] at e
  rw [perm213 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5409 (m : Model) : m.v 94 = m.v 375 → m.v 83 ≤ m.v 175 → False := by
  intro e alt
  rw [perm613 m, perm657 m] at e
  rw [perm213 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5419 (m : Model) : m.v 13 = m.v 31 → m.v 159 ≤ m.v 85 → False := by
  intro e alt
  rw [perm015 m, perm037 m] at e
  rw [perm237 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5425 (m : Model) : m.v 85 = m.v 159 → m.v 231 ≤ m.v 101 → False := by
  intro e alt
  rw [perm215 m, perm237 m] at e
  rw [perm437 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5430 (m : Model) : m.v 101 = m.v 231 → m.v 85 ≤ m.v 159 → False := by
  intro e alt
  rw [perm415 m, perm437 m] at e
  rw [perm215 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5435 (m : Model) : m.v 110 = m.v 247 → m.v 85 ≤ m.v 159 → False := by
  intro e alt
  rw [perm615 m, perm637 m] at e
  rw [perm215 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5453 (m : Model) : m.v 87 = m.v 157 → m.outer 751 → m.v 29 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm217 m, perm235 m] at e
  rw [perm035 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5456 (m : Model) : m.v 87 = m.v 157 → ¬ m.outer 751 → m.v 229 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm217 m, perm235 m] at e
  rw [perm435 m, perm417 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5461 (m : Model) : m.v 103 = m.v 229 → m.outer 751 → m.v 29 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm417 m, perm435 m] at e
  rw [perm035 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5463 (m : Model) : m.v 103 = m.v 229 → m.outer 751 → m.v 157 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm417 m, perm435 m] at e
  rw [perm235 m, perm217 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5466 (m : Model) : m.v 103 = m.v 229 → ¬ m.outer 751 → m.v 238 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm417 m, perm435 m] at e
  rw [perm635 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5478 (m : Model) : m.v 87 = m.v 157 → m.v 103 = m.v 229 → False := by
  intro e e₂
  rw [perm217 m, perm235 m] at e
  rw [perm417 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5479 (m : Model) : m.v 87 = m.v 157 → m.v 119 = m.v 238 → False := by
  intro e e₂
  rw [perm217 m, perm235 m] at e
  rw [perm617 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5480 (m : Model) : m.v 103 = m.v 229 → m.v 119 = m.v 238 → False := by
  intro e e₂
  rw [perm417 m, perm435 m] at e
  rw [perm617 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5494 (m : Model) : m.v 92 = m.v 311 → m.v 83 ≤ m.v 183 → False := by
  intro e alt
  rw [perm413 m, perm467 m] at e
  rw [perm213 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c5499 (m : Model) : m.v 93 = m.v 375 → m.v 83 ≤ m.v 183 → False := by
  intro e alt
  rw [perm513 m, perm567 m] at e
  rw [perm213 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 6)
  · exact alt

theorem c5520 (m : Model) : m.v 102 = m.v 231 → m.v 86 ≤ m.v 159 → False := by
  intro e alt
  rw [perm416 m, perm437 m] at e
  rw [perm216 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c5524 (m : Model) : m.v 110 = m.v 239 → m.v 14 ≤ m.v 31 → False := by
  intro e alt
  rw [perm516 m, perm537 m] at e
  rw [perm016 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c5525 (m : Model) : m.v 110 = m.v 239 → m.v 86 ≤ m.v 159 → False := by
  intro e alt
  rw [perm516 m, perm537 m] at e
  rw [perm216 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c5526 (m : Model) : m.v 110 = m.v 239 → m.v 102 ≤ m.v 231 → False := by
  intro e alt
  rw [perm516 m, perm537 m] at e
  rw [perm416 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c5529 (m : Model) : m.v 14 = m.v 31 → m.v 110 = m.v 239 → False := by
  intro e e₂
  rw [perm016 m, perm037 m] at e
  rw [perm516 m, perm537 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5531 (m : Model) : m.v 86 = m.v 159 → m.v 110 = m.v 239 → False := by
  intro e e₂
  rw [perm216 m, perm237 m] at e
  rw [perm516 m, perm537 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5532 (m : Model) : m.v 102 = m.v 231 → m.v 110 = m.v 239 → False := by
  intro e e₂
  rw [perm416 m, perm437 m] at e
  rw [perm516 m, perm537 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5543 (m : Model) : m.v 87 = m.v 158 → m.outer 759 → m.v 30 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm217 m, perm236 m] at e
  rw [perm036 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5548 (m : Model) : m.v 87 = m.v 158 → ¬ m.outer 759 → m.v 238 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm217 m, perm236 m] at e
  rw [perm536 m, perm517 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5554 (m : Model) : m.v 103 = m.v 230 → ¬ m.outer 759 → m.v 87 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm417 m, perm436 m] at e
  rw [perm217 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5555 (m : Model) : m.v 103 = m.v 230 → m.outer 759 → m.v 111 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm417 m, perm436 m] at e
  rw [perm517 m, perm536 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5568 (m : Model) : m.v 87 = m.v 158 → m.v 103 = m.v 230 → False := by
  intro e e₂
  rw [perm217 m, perm236 m] at e
  rw [perm417 m, perm436 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5574 (m : Model) : m.v 12 = m.v 46 → m.v 238 ≤ m.v 92 → False := by
  intro e alt
  rw [perm014 m, perm056 m] at e
  rw [perm356 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5584 (m : Model) : m.v 92 = m.v 238 → m.v 84 ≤ m.v 174 → False := by
  intro e alt
  rw [perm314 m, perm356 m] at e
  rw [perm214 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5589 (m : Model) : m.v 103 = m.v 375 → m.v 84 ≤ m.v 174 → False := by
  intro e alt
  rw [perm714 m, perm756 m] at e
  rw [perm214 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5600 (m : Model) : m.v 13 = m.v 38 → m.v 230 ≤ m.v 93 → False := by
  intro e alt
  rw [perm015 m, perm046 m] at e
  rw [perm346 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5610 (m : Model) : m.v 93 = m.v 230 → m.v 85 ≤ m.v 166 → False := by
  intro e alt
  rw [perm315 m, perm346 m] at e
  rw [perm215 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5615 (m : Model) : m.v 111 = m.v 311 → m.v 85 ≤ m.v 166 → False := by
  intro e alt
  rw [perm715 m, perm746 m] at e
  rw [perm215 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5643 (m : Model) : m.v 94 = m.v 229 → m.outer 814 → m.v 165 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm316 m, perm345 m] at e
  rw [perm245 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5646 (m : Model) : m.v 94 = m.v 229 → ¬ m.outer 814 → m.v 303 ≤ m.v 119 → False := by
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

theorem c5658 (m : Model) : m.v 86 = m.v 165 → m.v 94 = m.v 229 → False := by
  intro e e₂
  rw [perm216 m, perm245 m] at e
  rw [perm316 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5664 (m : Model) : m.v 12 = m.v 47 → m.v 239 ≤ m.v 92 → False := by
  intro e alt
  rw [perm014 m, perm057 m] at e
  rw [perm357 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5674 (m : Model) : m.v 92 = m.v 239 → m.v 84 ≤ m.v 175 → False := by
  intro e alt
  rw [perm314 m, perm357 m] at e
  rw [perm214 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5679 (m : Model) : m.v 102 = m.v 375 → m.v 84 ≤ m.v 175 → False := by
  intro e alt
  rw [perm614 m, perm657 m] at e
  rw [perm214 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5680 (m : Model) : m.v 102 = m.v 375 → m.v 92 ≤ m.v 239 → False := by
  intro e alt
  rw [perm614 m, perm657 m] at e
  rw [perm314 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c5690 (m : Model) : m.v 13 = m.v 39 → m.v 231 ≤ m.v 93 → False := by
  intro e alt
  rw [perm015 m, perm047 m] at e
  rw [perm347 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5695 (m : Model) : m.v 85 = m.v 167 → m.v 231 ≤ m.v 93 → False := by
  intro e alt
  rw [perm215 m, perm247 m] at e
  rw [perm347 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5700 (m : Model) : m.v 93 = m.v 231 → m.v 85 ≤ m.v 167 → False := by
  intro e alt
  rw [perm315 m, perm347 m] at e
  rw [perm215 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5705 (m : Model) : m.v 110 = m.v 311 → m.v 85 ≤ m.v 167 → False := by
  intro e alt
  rw [perm615 m, perm647 m] at e
  rw [perm215 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5706 (m : Model) : m.v 110 = m.v 311 → m.v 93 ≤ m.v 231 → False := by
  intro e alt
  rw [perm615 m, perm647 m] at e
  rw [perm315 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c5734 (m : Model) : m.v 95 = m.v 229 → ¬ m.outer 815 → m.v 87 ≤ m.v 165 → False := by
  intro e p alt
  rw [perm317 m, perm345 m] at e
  rw [perm217 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5735 (m : Model) : m.v 95 = m.v 229 → m.outer 815 → m.v 119 ≤ m.v 302 → False := by
  intro e p alt
  rw [perm317 m, perm345 m] at e
  rw [perm617 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5748 (m : Model) : m.v 87 = m.v 165 → m.v 95 = m.v 229 → False := by
  intro e e₂
  rw [perm217 m, perm245 m] at e
  rw [perm317 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5765 (m : Model) : m.v 92 = m.v 247 → m.v 375 ≤ m.v 101 → False := by
  intro e alt
  rw [perm314 m, perm367 m] at e
  rw [perm567 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c5769 (m : Model) : m.v 101 = m.v 375 → m.v 84 ≤ m.v 183 → False := by
  intro e alt
  rw [perm514 m, perm567 m] at e
  rw [perm214 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c5770 (m : Model) : m.v 101 = m.v 375 → m.v 92 ≤ m.v 247 → False := by
  intro e alt
  rw [perm514 m, perm567 m] at e
  rw [perm314 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c5785 (m : Model) : m.v 86 = m.v 167 → m.v 231 ≤ m.v 94 → False := by
  intro e alt
  rw [perm216 m, perm247 m] at e
  rw [perm347 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c5795 (m : Model) : m.v 110 = m.v 303 → m.v 86 ≤ m.v 167 → False := by
  intro e alt
  rw [perm516 m, perm547 m] at e
  rw [perm216 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c5796 (m : Model) : m.v 110 = m.v 303 → m.v 94 ≤ m.v 231 → False := by
  intro e alt
  rw [perm516 m, perm547 m] at e
  rw [perm316 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c5854 (m : Model) : m.v 93 = m.v 247 → m.v 85 ≤ m.v 183 → False := by
  intro e alt
  rw [perm315 m, perm367 m] at e
  rw [perm215 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c5858 (m : Model) : m.v 101 = m.v 311 → m.v 13 ≤ m.v 55 → False := by
  intro e alt
  rw [perm415 m, perm467 m] at e
  rw [perm015 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c5859 (m : Model) : m.v 101 = m.v 311 → m.v 85 ≤ m.v 183 → False := by
  intro e alt
  rw [perm415 m, perm467 m] at e
  rw [perm215 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c5870 (m : Model) : m.v 14 = m.v 47 → m.v 239 ≤ m.v 94 → False := by
  intro e alt
  rw [perm016 m, perm057 m] at e
  rw [perm357 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c5875 (m : Model) : m.v 86 = m.v 175 → m.v 239 ≤ m.v 94 → False := by
  intro e alt
  rw [perm216 m, perm257 m] at e
  rw [perm357 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c5880 (m : Model) : m.v 94 = m.v 239 → m.v 86 ≤ m.v 175 → False := by
  intro e alt
  rw [perm316 m, perm357 m] at e
  rw [perm216 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c5885 (m : Model) : m.v 102 = m.v 303 → m.v 86 ≤ m.v 175 → False := by
  intro e alt
  rw [perm416 m, perm457 m] at e
  rw [perm216 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c5886 (m : Model) : m.v 102 = m.v 303 → m.v 94 ≤ m.v 239 → False := by
  intro e alt
  rw [perm416 m, perm457 m] at e
  rw [perm316 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c5950 (m : Model) : m.v 159 = m.v 303 → m.v 158 ≤ m.v 302 → False := by
  intro e alt
  rw [perm723 m, perm745 m] at e
  rw [perm623 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5959 (m : Model) : m.v 20 = m.v 29 → m.v 93 ≤ m.v 84 → False := by
  intro e alt
  rw [perm024 m, perm035 m] at e
  rw [perm135 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5971 (m : Model) : m.v 166 = m.v 238 → m.v 239 ≤ m.v 167 → False := by
  intro e alt
  rw [perm624 m, perm635 m] at e
  rw [perm735 m, perm724 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5976 (m : Model) : m.v 167 = m.v 239 → m.v 166 ≤ m.v 238 → False := by
  intro e alt
  rw [perm724 m, perm735 m] at e
  rw [perm624 m, perm635 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5985 (m : Model) : m.v 21 = m.v 28 → m.outer 1253 → m.v 85 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5987 (m : Model) : m.v 21 = m.v 28 → m.outer 1253 → m.v 174 ≤ m.v 230 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm625 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5990 (m : Model) : m.v 21 = m.v 28 → ¬ m.outer 1253 → m.v 231 ≤ m.v 175 → False := by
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


end RectangularCircumradii.Signed.Eight
