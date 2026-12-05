import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c19972 (m : Model) : m.v 314 = m.v 377 → m.outer 2563 → m.v 41 ≤ m.v 34 → False := by
  intro e p alt
  rw [perm837 m, perm845 m] at e
  rw [perm045 m, perm037 m] at alt
  apply strict_cross (m.hp 0) (m.hp 8) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c19979 (m : Model) : m.v 314 = m.v 377 → ¬ m.outer 2563 → m.v 304 ≤ m.v 375 → False := by
  intro e p alt
  rw [perm837 m, perm845 m] at e
  rw [perm637 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 8) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c19980 (m : Model) : m.v 34 = m.v 41 → m.v 115 = m.v 122 → False := by
  intro e e₂
  rw [perm037 m, perm045 m] at e
  rw [perm137 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c20019 (m : Model) : m.v 286 = m.v 476 → m.v 285 ≤ m.v 467 → False := by
  intro e alt
  rw [perm734 m, perm758 m] at e
  rw [perm634 m, perm658 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c20059 (m : Model) : m.v 295 = m.v 395 → m.v 294 ≤ m.v 386 → False := by
  intro e alt
  rw [perm735 m, perm748 m] at e
  rw [perm635 m, perm648 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c20120 (m : Model) : m.v 35 = m.v 41 → m.v 116 = m.v 122 → False := by
  intro e e₂
  rw [perm038 m, perm045 m] at e
  rw [perm138 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c20159 (m : Model) : m.v 287 = m.v 557 → m.v 284 ≤ m.v 466 → False := by
  intro e alt
  rw [perm834 m, perm867 m] at e
  rw [perm534 m, perm567 m] at alt
  apply strict_cross (m.hp 5) (m.hp 8) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c20199 (m : Model) : m.v 305 = m.v 395 → m.v 294 ≤ m.v 376 → False := by
  intro e alt
  rw [perm836 m, perm847 m] at e
  rw [perm536 m, perm547 m] at alt
  apply strict_cross (m.hp 5) (m.hp 8) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c20299 (m : Model) : m.v 286 = m.v 557 → m.v 284 ≤ m.v 467 → False := by
  intro e alt
  rw [perm734 m, perm768 m] at e
  rw [perm534 m, perm568 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 6)
  · exact alt

theorem c20339 (m : Model) : m.v 304 = m.v 395 → m.v 294 ≤ m.v 377 → False := by
  intro e alt
  rw [perm736 m, perm748 m] at e
  rw [perm536 m, perm548 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 4)
  · exact alt

theorem c20439 (m : Model) : m.v 285 = m.v 557 → m.v 284 ≤ m.v 476 → False := by
  intro e alt
  rw [perm634 m, perm678 m] at e
  rw [perm534 m, perm578 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 7)
  · exact alt

theorem c20479 (m : Model) : m.v 304 = m.v 386 → m.v 295 ≤ m.v 377 → False := by
  intro e alt
  rw [perm637 m, perm648 m] at e
  rw [perm537 m, perm548 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 7) (m.hp 4)
  · exact alt

theorem c20522 (m : Model) : m.v 296 = m.v 376 → m.outer 2582 → m.v 43 ≤ m.v 35 → False := by
  intro e p alt
  rw [perm538 m, perm547 m] at e
  rw [perm047 m, perm038 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c20529 (m : Model) : m.v 296 = m.v 376 → ¬ m.outer 2582 → m.v 385 ≤ m.v 305 → False := by
  intro e p alt
  rw [perm538 m, perm547 m] at e
  rw [perm647 m, perm638 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c20534 (m : Model) : m.v 305 = m.v 385 → m.outer 2582 → m.v 124 ≤ m.v 116 → False := by
  intro e p alt
  rw [perm638 m, perm647 m] at e
  rw [perm147 m, perm138 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c20539 (m : Model) : m.v 305 = m.v 385 → ¬ m.outer 2582 → m.v 296 ≤ m.v 376 → False := by
  intro e p alt
  rw [perm638 m, perm647 m] at e
  rw [perm538 m, perm547 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c20549 (m : Model) : m.v 296 = m.v 376 → m.v 305 = m.v 385 → False := by
  intro e e₂
  rw [perm538 m, perm547 m] at e
  rw [perm638 m, perm647 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 9) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c20579 (m : Model) : m.v 296 = m.v 557 → m.v 284 ≤ m.v 385 → False := by
  intro e alt
  rw [perm835 m, perm867 m] at e
  rw [perm435 m, perm467 m] at alt
  apply strict_cross (m.hp 4) (m.hp 8) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c20619 (m : Model) : m.v 305 = m.v 476 → m.v 285 ≤ m.v 376 → False := by
  intro e alt
  rw [perm836 m, perm857 m] at e
  rw [perm436 m, perm457 m] at alt
  apply strict_cross (m.hp 4) (m.hp 8) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c20705 (m : Model) : m.v 194 = m.v 224 → m.v 113 ≤ m.v 143 → False := by
  intro e alt
  rw [perm235 m, perm268 m] at e
  rw [perm135 m, perm168 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c20719 (m : Model) : m.v 295 = m.v 557 → m.v 284 ≤ m.v 386 → False := by
  intro e alt
  rw [perm735 m, perm768 m] at e
  rw [perm435 m, perm468 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c20759 (m : Model) : m.v 304 = m.v 476 → m.v 285 ≤ m.v 377 → False := by
  intro e alt
  rw [perm736 m, perm758 m] at e
  rw [perm436 m, perm458 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c20814 (m : Model) : m.v 314 = m.v 466 → m.outer 2654 → m.v 132 ≤ m.v 116 → False := by
  intro e p alt
  rw [perm738 m, perm756 m] at e
  rw [perm156 m, perm138 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c20819 (m : Model) : m.v 314 = m.v 466 → ¬ m.outer 2654 → m.v 287 ≤ m.v 375 → False := by
  intro e p alt
  rw [perm738 m, perm756 m] at e
  rw [perm438 m, perm456 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c20859 (m : Model) : m.v 294 = m.v 557 → m.v 284 ≤ m.v 395 → False := by
  intro e alt
  rw [perm635 m, perm678 m] at e
  rw [perm435 m, perm478 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 7)
  · exact alt

theorem c20899 (m : Model) : m.v 304 = m.v 467 → m.v 286 ≤ m.v 377 → False := by
  intro e alt
  rw [perm637 m, perm658 m] at e
  rw [perm437 m, perm458 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 7) (m.hp 5)
  · exact alt

theorem c20954 (m : Model) : m.v 305 = m.v 466 → m.outer 2663 → m.v 133 ≤ m.v 116 → False := by
  intro e p alt
  rw [perm638 m, perm657 m] at e
  rw [perm157 m, perm138 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c20959 (m : Model) : m.v 305 = m.v 466 → ¬ m.outer 2663 → m.v 287 ≤ m.v 376 → False := by
  intro e p alt
  rw [perm638 m, perm657 m] at e
  rw [perm438 m, perm457 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 3) (m.hp 8) (m.hp 5) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c20999 (m : Model) : m.v 294 = m.v 476 → m.v 285 ≤ m.v 395 → False := by
  intro e alt
  rw [perm536 m, perm578 m] at e
  rw [perm436 m, perm478 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 7)
  · exact alt

theorem c21039 (m : Model) : m.v 295 = m.v 467 → m.v 286 ≤ m.v 386 → False := by
  intro e alt
  rw [perm537 m, perm568 m] at e
  rw [perm437 m, perm468 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 7) (m.hp 6)
  · exact alt

theorem c21139 (m : Model) : m.v 377 = m.v 557 → m.v 284 ≤ m.v 304 → False := by
  intro e alt
  rw [perm845 m, perm867 m] at e
  rw [perm345 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c21179 (m : Model) : m.v 386 = m.v 476 → m.v 285 ≤ m.v 295 → False := by
  intro e alt
  rw [perm846 m, perm857 m] at e
  rw [perm346 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 8) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c21279 (m : Model) : m.v 376 = m.v 557 → m.v 284 ≤ m.v 305 → False := by
  intro e alt
  rw [perm745 m, perm768 m] at e
  rw [perm345 m, perm368 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c21319 (m : Model) : m.v 385 = m.v 476 → m.v 285 ≤ m.v 296 → False := by
  intro e alt
  rw [perm746 m, perm758 m] at e
  rw [perm346 m, perm358 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c21346 (m : Model) : m.v 125 = m.v 132 → m.outer 3383 → m.v 287 ≤ m.v 294 → False := by
  intro e p alt
  rw [perm148 m, perm156 m] at e
  rw [perm348 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c21349 (m : Model) : m.v 125 = m.v 132 → ¬ m.outer 3383 → m.v 466 ≤ m.v 395 → False := by
  intro e p alt
  rw [perm148 m, perm156 m] at e
  rw [perm756 m, perm748 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c21364 (m : Model) : m.v 287 = m.v 294 → m.outer 3383 → m.v 132 ≤ m.v 125 → False := by
  intro e p alt
  rw [perm348 m, perm356 m] at e
  rw [perm156 m, perm148 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c21369 (m : Model) : m.v 287 = m.v 294 → ¬ m.outer 3383 → m.v 466 ≤ m.v 395 → False := by
  intro e p alt
  rw [perm348 m, perm356 m] at e
  rw [perm756 m, perm748 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c21385 (m : Model) : m.v 125 = m.v 132 → m.v 287 = m.v 294 → False := by
  intro e e₂
  rw [perm148 m, perm156 m] at e
  rw [perm348 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21386 (m : Model) : m.v 125 = m.v 132 → m.v 395 = m.v 466 → False := by
  intro e e₂
  rw [perm148 m, perm156 m] at e
  rw [perm748 m, perm756 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 7) (one_anchor (m.hp 1) (m.hp 7) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21389 (m : Model) : m.v 287 = m.v 294 → m.v 395 = m.v 466 → False := by
  intro e e₂
  rw [perm348 m, perm356 m] at e
  rw [perm748 m, perm756 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 9) ≠ 7) (one_anchor (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21419 (m : Model) : m.v 375 = m.v 557 → m.v 284 ≤ m.v 314 → False := by
  intro e alt
  rw [perm645 m, perm678 m] at e
  rw [perm345 m, perm378 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 7)
  · exact alt

theorem c21459 (m : Model) : m.v 385 = m.v 467 → m.v 286 ≤ m.v 296 → False := by
  intro e alt
  rw [perm647 m, perm658 m] at e
  rw [perm347 m, perm358 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 7) (m.hp 5)
  · exact alt

theorem c21486 (m : Model) : m.v 125 = m.v 133 → m.outer 3392 → m.v 287 ≤ m.v 295 → False := by
  intro e p alt
  rw [perm148 m, perm157 m] at e
  rw [perm348 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 7) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c21489 (m : Model) : m.v 125 = m.v 133 → ¬ m.outer 3392 → m.v 466 ≤ m.v 386 → False := by
  intro e p alt
  rw [perm148 m, perm157 m] at e
  rw [perm657 m, perm648 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c21526 (m : Model) : m.v 125 = m.v 133 → m.v 386 = m.v 466 → False := by
  intro e e₂
  rw [perm148 m, perm157 m] at e
  rw [perm648 m, perm657 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21529 (m : Model) : m.v 287 = m.v 295 → m.v 386 = m.v 466 → False := by
  intro e e₂
  rw [perm348 m, perm357 m] at e
  rw [perm648 m, perm657 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 9) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 8) (m.hp 5) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21559 (m : Model) : m.v 375 = m.v 476 → m.v 285 ≤ m.v 314 → False := by
  intro e alt
  rw [perm546 m, perm578 m] at e
  rw [perm346 m, perm378 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) (m.hp 7) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 7)
  · exact alt

theorem c21599 (m : Model) : m.v 376 = m.v 467 → m.v 286 ≤ m.v 305 → False := by
  intro e alt
  rw [perm547 m, perm568 m] at e
  rw [perm347 m, perm368 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 7) (m.hp 6)
  · exact alt

theorem c21699 (m : Model) : m.v 375 = m.v 395 → m.v 294 ≤ m.v 314 → False := by
  intro e alt
  rw [perm456 m, perm478 m] at e
  rw [perm356 m, perm378 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 7) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 7)
  · exact alt

theorem c21739 (m : Model) : m.v 376 = m.v 386 → m.v 295 ≤ m.v 305 → False := by
  intro e alt
  rw [perm457 m, perm468 m] at e
  rw [perm357 m, perm368 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) (m.hp 6) (m.hp 8) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 7) (m.hp 6)
  · exact alt

theorem c21805 (m : Model) : m.v 134 = m.v 142 → m.v 296 = m.v 304 → False := by
  intro e e₂
  rw [perm158 m, perm167 m] at e
  rw [perm358 m, perm367 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21806 (m : Model) : m.v 134 = m.v 142 → m.v 377 = m.v 385 → False := by
  intro e e₂
  rw [perm158 m, perm167 m] at e
  rw [perm458 m, perm467 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 9) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21809 (m : Model) : m.v 296 = m.v 304 → m.v 377 = m.v 385 → False := by
  intro e e₂
  rw [perm358 m, perm367 m] at e
  rw [perm458 m, perm467 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 9) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 8) (m.hp 6) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c21810 (m : Model) : ¬ m.q 102 = 1 → ¬ m.q 103 = 1 → ¬ m.q 112 = 1 → ¬ m.q 193 = 1 → ¬ m.q 922 = 1 → ¬ m.v 13 = m.v 193 → ¬ m.v 22 = m.v 112 → ¬ m.v 31 = m.v 103 → ¬ m.v 12 = m.v 193 → ¬ m.v 21 = m.v 112 → ¬ m.v 31 = m.v 102 → ¬ m.v 11 = m.v 193 → ¬ m.v 21 = m.v 103 → ¬ m.v 22 = m.v 102 → ¬ m.v 11 = m.v 112 → ¬ m.v 12 = m.v 103 → ¬ m.v 13 = m.v 102 → ¬ m.v 11 = m.v 31 → ¬ m.v 12 = m.v 22 → ¬ m.v 13 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 3, 4]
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

theorem c21811 (m : Model) : ¬ m.q 102 = 1 → ¬ m.q 104 = 1 → ¬ m.q 113 = 1 → ¬ m.q 194 = 1 → ¬ m.q 923 = 1 → ¬ m.v 14 = m.v 194 → ¬ m.v 23 = m.v 113 → ¬ m.v 32 = m.v 104 → ¬ m.v 12 = m.v 194 → ¬ m.v 21 = m.v 113 → ¬ m.v 32 = m.v 102 → ¬ m.v 11 = m.v 194 → ¬ m.v 21 = m.v 104 → ¬ m.v 23 = m.v 102 → ¬ m.v 11 = m.v 113 → ¬ m.v 12 = m.v 104 → ¬ m.v 14 = m.v 102 → ¬ m.v 11 = m.v 32 → ¬ m.v 12 = m.v 23 → ¬ m.v 14 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 3, 5]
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

theorem c21812 (m : Model) : ¬ m.q 102 = 1 → ¬ m.q 105 = 1 → ¬ m.q 114 = 1 → ¬ m.q 195 = 1 → ¬ m.q 924 = 1 → ¬ m.v 15 = m.v 195 → ¬ m.v 24 = m.v 114 → ¬ m.v 33 = m.v 105 → ¬ m.v 12 = m.v 195 → ¬ m.v 21 = m.v 114 → ¬ m.v 33 = m.v 102 → ¬ m.v 11 = m.v 195 → ¬ m.v 21 = m.v 105 → ¬ m.v 24 = m.v 102 → ¬ m.v 11 = m.v 114 → ¬ m.v 12 = m.v 105 → ¬ m.v 15 = m.v 102 → ¬ m.v 11 = m.v 33 → ¬ m.v 12 = m.v 24 → ¬ m.v 15 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 3, 6]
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

theorem c21813 (m : Model) : ¬ m.q 102 = 1 → ¬ m.q 106 = 1 → ¬ m.q 115 = 1 → ¬ m.q 196 = 1 → ¬ m.q 925 = 1 → ¬ m.v 16 = m.v 196 → ¬ m.v 25 = m.v 115 → ¬ m.v 34 = m.v 106 → ¬ m.v 12 = m.v 196 → ¬ m.v 21 = m.v 115 → ¬ m.v 34 = m.v 102 → ¬ m.v 11 = m.v 196 → ¬ m.v 21 = m.v 106 → ¬ m.v 25 = m.v 102 → ¬ m.v 11 = m.v 115 → ¬ m.v 12 = m.v 106 → ¬ m.v 16 = m.v 102 → ¬ m.v 11 = m.v 34 → ¬ m.v 12 = m.v 25 → ¬ m.v 16 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 3, 7]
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

theorem c21814 (m : Model) : ¬ m.q 102 = 1 → ¬ m.q 107 = 1 → ¬ m.q 116 = 1 → ¬ m.q 197 = 1 → ¬ m.q 926 = 1 → ¬ m.v 17 = m.v 197 → ¬ m.v 26 = m.v 116 → ¬ m.v 35 = m.v 107 → ¬ m.v 12 = m.v 197 → ¬ m.v 21 = m.v 116 → ¬ m.v 35 = m.v 102 → ¬ m.v 11 = m.v 197 → ¬ m.v 21 = m.v 107 → ¬ m.v 26 = m.v 102 → ¬ m.v 11 = m.v 116 → ¬ m.v 12 = m.v 107 → ¬ m.v 17 = m.v 102 → ¬ m.v 11 = m.v 35 → ¬ m.v 12 = m.v 26 → ¬ m.v 17 = m.v 21 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 3, 8]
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

theorem c21815 (m : Model) : ¬ m.q 103 = 1 → ¬ m.q 104 = 1 → ¬ m.q 122 = 1 → ¬ m.q 203 = 1 → ¬ m.q 932 = 1 → ¬ m.v 14 = m.v 203 → ¬ m.v 23 = m.v 122 → ¬ m.v 41 = m.v 104 → ¬ m.v 13 = m.v 203 → ¬ m.v 22 = m.v 122 → ¬ m.v 41 = m.v 103 → ¬ m.v 11 = m.v 203 → ¬ m.v 22 = m.v 104 → ¬ m.v 23 = m.v 103 → ¬ m.v 11 = m.v 122 → ¬ m.v 13 = m.v 104 → ¬ m.v 14 = m.v 103 → ¬ m.v 11 = m.v 41 → ¬ m.v 13 = m.v 23 → ¬ m.v 14 = m.v 22 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 4, 5]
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

theorem c21816 (m : Model) : ¬ m.q 103 = 1 → ¬ m.q 105 = 1 → ¬ m.q 123 = 1 → ¬ m.q 204 = 1 → ¬ m.q 933 = 1 → ¬ m.v 15 = m.v 204 → ¬ m.v 24 = m.v 123 → ¬ m.v 42 = m.v 105 → ¬ m.v 13 = m.v 204 → ¬ m.v 22 = m.v 123 → ¬ m.v 42 = m.v 103 → ¬ m.v 11 = m.v 204 → ¬ m.v 22 = m.v 105 → ¬ m.v 24 = m.v 103 → ¬ m.v 11 = m.v 123 → ¬ m.v 13 = m.v 105 → ¬ m.v 15 = m.v 103 → ¬ m.v 11 = m.v 42 → ¬ m.v 13 = m.v 24 → ¬ m.v 15 = m.v 22 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 4, 6]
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

theorem c21819 (m : Model) : ¬ m.q 104 = 1 → ¬ m.q 105 = 1 → ¬ m.q 132 = 1 → ¬ m.q 213 = 1 → ¬ m.q 942 = 1 → ¬ m.v 15 = m.v 213 → ¬ m.v 24 = m.v 132 → ¬ m.v 51 = m.v 105 → ¬ m.v 14 = m.v 213 → ¬ m.v 23 = m.v 132 → ¬ m.v 51 = m.v 104 → ¬ m.v 11 = m.v 213 → ¬ m.v 23 = m.v 105 → ¬ m.v 24 = m.v 104 → ¬ m.v 11 = m.v 132 → ¬ m.v 14 = m.v 105 → ¬ m.v 15 = m.v 104 → ¬ m.v 11 = m.v 51 → ¬ m.v 14 = m.v 24 → ¬ m.v 15 = m.v 23 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 2, 5, 6]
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

theorem c21825 (m : Model) : ¬ m.q 112 = 1 → ¬ m.q 113 = 1 → ¬ m.q 122 = 1 → ¬ m.q 284 = 1 → ¬ m.q 1013 = 1 → ¬ m.v 14 = m.v 284 → ¬ m.v 32 = m.v 122 → ¬ m.v 41 = m.v 113 → ¬ m.v 13 = m.v 284 → ¬ m.v 31 = m.v 122 → ¬ m.v 41 = m.v 112 → ¬ m.v 12 = m.v 284 → ¬ m.v 31 = m.v 113 → ¬ m.v 32 = m.v 112 → ¬ m.v 12 = m.v 122 → ¬ m.v 13 = m.v 113 → ¬ m.v 14 = m.v 112 → ¬ m.v 12 = m.v 41 → ¬ m.v 13 = m.v 32 → ¬ m.v 14 = m.v 31 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 3, 4, 5]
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

theorem c21826 (m : Model) : ¬ m.q 112 = 1 → ¬ m.q 114 = 1 → ¬ m.q 123 = 1 → ¬ m.q 285 = 1 → ¬ m.q 1014 = 1 → ¬ m.v 15 = m.v 285 → ¬ m.v 33 = m.v 123 → ¬ m.v 42 = m.v 114 → ¬ m.v 13 = m.v 285 → ¬ m.v 31 = m.v 123 → ¬ m.v 42 = m.v 112 → ¬ m.v 12 = m.v 285 → ¬ m.v 31 = m.v 114 → ¬ m.v 33 = m.v 112 → ¬ m.v 12 = m.v 123 → ¬ m.v 13 = m.v 114 → ¬ m.v 15 = m.v 112 → ¬ m.v 12 = m.v 42 → ¬ m.v 13 = m.v 33 → ¬ m.v 15 = m.v 31 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 3, 4, 6]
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

theorem c21829 (m : Model) : ¬ m.q 113 = 1 → ¬ m.q 114 = 1 → ¬ m.q 132 = 1 → ¬ m.q 294 = 1 → ¬ m.q 1023 = 1 → ¬ m.v 15 = m.v 294 → ¬ m.v 33 = m.v 132 → ¬ m.v 51 = m.v 114 → ¬ m.v 14 = m.v 294 → ¬ m.v 32 = m.v 132 → ¬ m.v 51 = m.v 113 → ¬ m.v 12 = m.v 294 → ¬ m.v 32 = m.v 114 → ¬ m.v 33 = m.v 113 → ¬ m.v 12 = m.v 132 → ¬ m.v 14 = m.v 114 → ¬ m.v 15 = m.v 113 → ¬ m.v 12 = m.v 51 → ¬ m.v 14 = m.v 33 → ¬ m.v 15 = m.v 32 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 3, 5, 6]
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

theorem c21831 (m : Model) : ¬ m.q 113 = 1 → ¬ m.q 116 = 1 → ¬ m.q 134 = 1 → ¬ m.q 296 = 1 → ¬ m.q 1025 = 1 → ¬ m.v 17 = m.v 296 → ¬ m.v 35 = m.v 134 → ¬ m.v 53 = m.v 116 → ¬ m.v 14 = m.v 296 → ¬ m.v 32 = m.v 134 → ¬ m.v 53 = m.v 113 → ¬ m.v 12 = m.v 296 → ¬ m.v 32 = m.v 116 → ¬ m.v 35 = m.v 113 → ¬ m.v 12 = m.v 134 → ¬ m.v 14 = m.v 116 → ¬ m.v 17 = m.v 113 → ¬ m.v 12 = m.v 53 → ¬ m.v 14 = m.v 35 → ¬ m.v 17 = m.v 32 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 1, 3, 5, 8]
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

theorem c21845 (m : Model) : ¬ m.q 193 = 1 → ¬ m.q 194 = 1 → ¬ m.q 203 = 1 → ¬ m.q 284 = 1 → ¬ m.q 1742 = 1 → ¬ m.v 23 = m.v 284 → ¬ m.v 32 = m.v 203 → ¬ m.v 41 = m.v 194 → ¬ m.v 22 = m.v 284 → ¬ m.v 31 = m.v 203 → ¬ m.v 41 = m.v 193 → ¬ m.v 21 = m.v 284 → ¬ m.v 31 = m.v 194 → ¬ m.v 32 = m.v 193 → ¬ m.v 21 = m.v 203 → ¬ m.v 22 = m.v 194 → ¬ m.v 23 = m.v 193 → ¬ m.v 21 = m.v 41 → ¬ m.v 22 = m.v 32 → ¬ m.v 23 = m.v 31 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 4, 5]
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

theorem c21846 (m : Model) : ¬ m.q 193 = 1 → ¬ m.q 195 = 1 → ¬ m.q 204 = 1 → ¬ m.q 285 = 1 → ¬ m.q 1743 = 1 → ¬ m.v 24 = m.v 285 → ¬ m.v 33 = m.v 204 → ¬ m.v 42 = m.v 195 → ¬ m.v 22 = m.v 285 → ¬ m.v 31 = m.v 204 → ¬ m.v 42 = m.v 193 → ¬ m.v 21 = m.v 285 → ¬ m.v 31 = m.v 195 → ¬ m.v 33 = m.v 193 → ¬ m.v 21 = m.v 204 → ¬ m.v 22 = m.v 195 → ¬ m.v 24 = m.v 193 → ¬ m.v 21 = m.v 42 → ¬ m.v 22 = m.v 33 → ¬ m.v 24 = m.v 31 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 4, 6]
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

theorem c21847 (m : Model) : ¬ m.q 193 = 1 → ¬ m.q 196 = 1 → ¬ m.q 205 = 1 → ¬ m.q 286 = 1 → ¬ m.q 1744 = 1 → ¬ m.v 25 = m.v 286 → ¬ m.v 34 = m.v 205 → ¬ m.v 43 = m.v 196 → ¬ m.v 22 = m.v 286 → ¬ m.v 31 = m.v 205 → ¬ m.v 43 = m.v 193 → ¬ m.v 21 = m.v 286 → ¬ m.v 31 = m.v 196 → ¬ m.v 34 = m.v 193 → ¬ m.v 21 = m.v 205 → ¬ m.v 22 = m.v 196 → ¬ m.v 25 = m.v 193 → ¬ m.v 21 = m.v 43 → ¬ m.v 22 = m.v 34 → ¬ m.v 25 = m.v 31 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 4, 7]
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

theorem c21848 (m : Model) : ¬ m.q 193 = 1 → ¬ m.q 197 = 1 → ¬ m.q 206 = 1 → ¬ m.q 287 = 1 → ¬ m.q 1745 = 1 → ¬ m.v 26 = m.v 287 → ¬ m.v 35 = m.v 206 → ¬ m.v 44 = m.v 197 → ¬ m.v 22 = m.v 287 → ¬ m.v 31 = m.v 206 → ¬ m.v 44 = m.v 193 → ¬ m.v 21 = m.v 287 → ¬ m.v 31 = m.v 197 → ¬ m.v 35 = m.v 193 → ¬ m.v 21 = m.v 206 → ¬ m.v 22 = m.v 197 → ¬ m.v 26 = m.v 193 → ¬ m.v 21 = m.v 44 → ¬ m.v 22 = m.v 35 → ¬ m.v 26 = m.v 31 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 4, 8]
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


end RectangularCircumradii.Signed.Nine
