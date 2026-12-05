import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c12932 (m : Model) : m.v 15 = m.v 22 → m.outer 933 → m.v 114 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm016 m, perm024 m] at e
  rw [perm316 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c12939 (m : Model) : m.v 15 = m.v 22 → ¬ m.outer 933 → m.v 206 ≤ m.v 143 → False := by
  intro e p alt
  rw [perm016 m, perm024 m] at e
  rw [perm824 m, perm816 m] at alt
  apply strict_cross (m.hp 8) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c13272 (m : Model) : m.v 11 = m.v 51 → m.v 294 ≤ m.v 102 → False := by
  intro e alt
  rw [perm012 m, perm056 m] at e
  rw [perm356 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c13312 (m : Model) : m.v 14 = m.v 24 → m.v 195 ≤ m.v 113 → False := by
  intro e alt
  rw [perm015 m, perm026 m] at e
  rw [perm326 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c13400 (m : Model) : m.v 15 = m.v 23 → m.v 114 = m.v 194 → False := by
  intro e e₂
  rw [perm016 m, perm025 m] at e
  rw [perm316 m, perm325 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c14132 (m : Model) : m.v 115 = m.v 376 → m.v 114 ≤ m.v 375 → False := by
  intro e alt
  rw [perm713 m, perm745 m] at e
  rw [perm613 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c14138 (m : Model) : m.v 116 = m.v 377 → m.v 114 ≤ m.v 375 → False := by
  intro e alt
  rw [perm813 m, perm845 m] at e
  rw [perm613 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c14172 (m : Model) : m.v 124 = m.v 295 → m.v 123 ≤ m.v 294 → False := by
  intro e alt
  rw [perm714 m, perm735 m] at e
  rw [perm614 m, perm635 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c14178 (m : Model) : m.v 125 = m.v 296 → m.v 123 ≤ m.v 294 → False := by
  intro e alt
  rw [perm814 m, perm835 m] at e
  rw [perm614 m, perm635 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c14247 (m : Model) : m.v 132 = m.v 285 → m.v 133 = m.v 286 → False := by
  intro e e₂
  rw [perm615 m, perm634 m] at e
  rw [perm715 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 9) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c14249 (m : Model) : m.v 133 = m.v 286 → m.v 134 = m.v 287 → False := by
  intro e e₂
  rw [perm715 m, perm734 m] at e
  rw [perm815 m, perm834 m] at e₂
  exact m.ord.injective.ne (by decide : (7 : Fin 9) ≠ 8) (one_anchor (m.hp 7) (m.hp 8) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c14342 (m : Model) : m.v 105 = m.v 193 → m.outer 1014 → m.v 31 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm216 m, perm234 m] at e
  rw [perm034 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c14349 (m : Model) : m.v 105 = m.v 193 → ¬ m.outer 1014 → m.v 287 ≤ m.v 143 → False := by
  intro e p alt
  rw [perm216 m, perm234 m] at e
  rw [perm834 m, perm816 m] at alt
  apply strict_cross (m.hp 8) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c14380 (m : Model) : m.v 15 = m.v 31 → m.v 105 = m.v 193 → False := by
  intro e e₂
  rw [perm016 m, perm034 m] at e
  rw [perm216 m, perm234 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c14586 (m : Model) : m.v 122 = m.v 296 → m.v 305 ≤ m.v 123 → False := by
  intro e alt
  rw [perm514 m, perm538 m] at e
  rw [perm638 m, perm614 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 8) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c14762 (m : Model) : m.v 105 = m.v 194 → m.outer 1023 → m.v 32 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm216 m, perm235 m] at e
  rw [perm035 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c14765 (m : Model) : m.v 105 = m.v 194 → ¬ m.outer 1023 → m.v 284 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm216 m, perm235 m] at e
  rw [perm435 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c14800 (m : Model) : m.v 15 = m.v 32 → m.v 105 = m.v 194 → False := by
  intro e e₂
  rw [perm016 m, perm035 m] at e
  rw [perm216 m, perm235 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c14839 (m : Model) : m.v 116 = m.v 476 → m.v 114 ≤ m.v 466 → False := by
  intro e alt
  rw [perm813 m, perm857 m] at e
  rw [perm613 m, perm657 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c14879 (m : Model) : m.v 134 = m.v 314 → m.v 132 ≤ m.v 304 → False := by
  intro e alt
  rw [perm815 m, perm837 m] at e
  rw [perm615 m, perm637 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c15632 (m : Model) : m.v 143 = m.v 377 → m.outer 1104 → m.v 41 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm816 m, perm845 m] at e
  rw [perm045 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 8) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c15639 (m : Model) : m.v 143 = m.v 377 → ¬ m.outer 1104 → m.v 142 ≤ m.v 376 → False := by
  intro e p alt
  rw [perm816 m, perm845 m] at e
  rw [perm716 m, perm745 m] at alt
  apply strict_cross (m.hp 7) (m.hp 8) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 8) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c15846 (m : Model) : m.v 113 = m.v 287 → m.v 386 ≤ m.v 132 → False := by
  intro e alt
  rw [perm315 m, perm348 m] at e
  rw [perm648 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c15902 (m : Model) : m.v 143 = m.v 375 → m.outer 1106 → m.v 41 ≤ m.v 17 → False := by
  intro e p alt
  rw [perm618 m, perm645 m] at e
  rw [perm045 m, perm018 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c15909 (m : Model) : m.v 143 = m.v 375 → ¬ m.outer 1106 → m.v 376 ≤ m.v 152 → False := by
  intro e p alt
  rw [perm618 m, perm645 m] at e
  rw [perm745 m, perm718 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 8) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c15929 (m : Model) : m.v 143 = m.v 375 → m.v 152 = m.v 376 → False := by
  intro e e₂
  rw [perm618 m, perm645 m] at e
  rw [perm718 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 9) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 8) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c16184 (m : Model) : m.v 134 = m.v 375 → m.outer 1115 → m.v 204 ≤ m.v 107 → False := by
  intro e p alt
  rw [perm518 m, perm546 m] at e
  rw [perm246 m, perm218 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c16189 (m : Model) : m.v 134 = m.v 375 → ¬ m.outer 1115 → m.v 385 ≤ m.v 152 → False := by
  intro e p alt
  rw [perm518 m, perm546 m] at e
  rw [perm746 m, perm718 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 1) (m.hp 8) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c16209 (m : Model) : m.v 134 = m.v 375 → m.v 152 = m.v 385 → False := by
  intro e e₂
  rw [perm518 m, perm546 m] at e
  rw [perm718 m, perm746 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 9) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 8) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c16606 (m : Model) : m.v 125 = m.v 375 → m.outer 1196 → m.v 294 ≤ m.v 116 → False := by
  intro e p alt
  rw [perm418 m, perm456 m] at e
  rw [perm356 m, perm318 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c16609 (m : Model) : m.v 125 = m.v 375 → ¬ m.outer 1196 → m.v 466 ≤ m.v 152 → False := by
  intro e p alt
  rw [perm418 m, perm456 m] at e
  rw [perm756 m, perm718 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c16627 (m : Model) : m.v 116 = m.v 294 → m.v 125 = m.v 375 → False := by
  intro e e₂
  rw [perm318 m, perm356 m] at e
  rw [perm418 m, perm456 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 9) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c16629 (m : Model) : m.v 125 = m.v 375 → m.v 152 = m.v 466 → False := by
  intro e e₂
  rw [perm418 m, perm456 m] at e
  rw [perm718 m, perm756 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 9) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c16756 (m : Model) : m.v 143 = m.v 466 → m.outer 1205 → m.v 295 ≤ m.v 116 → False := by
  intro e p alt
  rw [perm618 m, perm657 m] at e
  rw [perm357 m, perm318 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 8) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c16759 (m : Model) : m.v 143 = m.v 466 → ¬ m.outer 1205 → m.v 125 ≤ m.v 376 → False := by
  intro e p alt
  rw [perm618 m, perm657 m] at e
  rw [perm418 m, perm457 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 8) (m.hp 5) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c16938 (m : Model) : m.v 197 = m.v 377 → m.v 195 ≤ m.v 375 → False := by
  intro e alt
  rw [perm823 m, perm845 m] at e
  rw [perm623 m, perm645 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c16978 (m : Model) : m.v 206 = m.v 296 → m.v 204 ≤ m.v 294 → False := by
  intro e alt
  rw [perm824 m, perm835 m] at e
  rw [perm624 m, perm635 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c16992 (m : Model) : m.v 23 = m.v 31 → m.outer 1742 → m.v 104 ≤ m.v 112 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c16995 (m : Model) : m.v 23 = m.v 31 → ¬ m.outer 1742 → m.v 285 ≤ m.v 213 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm634 m, perm625 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c17049 (m : Model) : m.v 214 = m.v 286 → m.v 215 = m.v 287 → False := by
  intro e e₂
  rw [perm725 m, perm734 m] at e
  rw [perm825 m, perm834 m] at e₂
  exact m.ord.injective.ne (by decide : (7 : Fin 9) ≠ 8) (one_anchor (m.hp 7) (m.hp 8) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c17078 (m : Model) : m.v 197 = m.v 386 → m.v 194 ≤ m.v 375 → False := by
  intro e alt
  rw [perm823 m, perm846 m] at e
  rw [perm523 m, perm546 m] at alt
  apply strict_cross (m.hp 5) (m.hp 8) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c17092 (m : Model) : m.v 22 = m.v 33 → m.v 114 ≤ m.v 103 → False := by
  intro e alt
  rw [perm024 m, perm036 m] at e
  rw [perm136 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c17118 (m : Model) : m.v 206 = m.v 305 → m.v 203 ≤ m.v 294 → False := by
  intro e alt
  rw [perm824 m, perm836 m] at e
  rw [perm524 m, perm536 m] at alt
  apply strict_cross (m.hp 5) (m.hp 8) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c17132 (m : Model) : m.v 24 = m.v 31 → m.outer 1743 → m.v 105 ≤ m.v 112 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm126 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c17135 (m : Model) : m.v 24 = m.v 31 → ¬ m.outer 1743 → m.v 284 ≤ m.v 213 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm534 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c17180 (m : Model) : m.v 24 = m.v 31 → m.v 105 = m.v 112 → False := by
  intro e e₂
  rw [perm026 m, perm034 m] at e
  rw [perm126 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c17460 (m : Model) : m.v 26 = m.v 31 → m.v 107 = m.v 112 → False := by
  intro e e₂
  rw [perm028 m, perm034 m] at e
  rw [perm128 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 8) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c17472 (m : Model) : m.v 21 = m.v 51 → m.v 132 ≤ m.v 102 → False := by
  intro e alt
  rw [perm023 m, perm056 m] at e
  rw [perm156 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c17512 (m : Model) : m.v 23 = m.v 33 → m.v 114 ≤ m.v 104 → False := by
  intro e alt
  rw [perm025 m, perm036 m] at e
  rw [perm136 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c17552 (m : Model) : m.v 24 = m.v 32 → m.outer 1752 → m.v 105 ≤ m.v 113 → False := by
  intro e p alt
  rw [perm026 m, perm035 m] at e
  rw [perm126 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c17559 (m : Model) : m.v 24 = m.v 32 → ¬ m.outer 1752 → m.v 296 ≤ m.v 224 → False := by
  intro e p alt
  rw [perm026 m, perm035 m] at e
  rw [perm835 m, perm826 m] at alt
  apply strict_cross (m.hp 8) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c17600 (m : Model) : m.v 24 = m.v 32 → m.v 105 = m.v 113 → False := by
  intro e e₂
  rw [perm026 m, perm035 m] at e
  rw [perm126 m, perm135 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c17603 (m : Model) : m.v 24 = m.v 32 → m.v 224 = m.v 296 → False := by
  intro e e₂
  rw [perm026 m, perm035 m] at e
  rw [perm826 m, perm835 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 8) (one_anchor (m.hp 0) (m.hp 8) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c17612 (m : Model) : m.v 21 = m.v 52 → m.v 133 ≤ m.v 102 → False := by
  intro e alt
  rw [perm023 m, perm057 m] at e
  rw [perm157 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c17740 (m : Model) : m.v 25 = m.v 32 → m.v 106 = m.v 113 → False := by
  intro e e₂
  rw [perm027 m, perm035 m] at e
  rw [perm127 m, perm135 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c17752 (m : Model) : m.v 21 = m.v 53 → m.v 134 ≤ m.v 102 → False := by
  intro e alt
  rw [perm023 m, perm058 m] at e
  rw [perm158 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 8) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c17792 (m : Model) : m.v 23 = m.v 35 → m.v 116 ≤ m.v 104 → False := by
  intro e alt
  rw [perm025 m, perm038 m] at e
  rw [perm138 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 8) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c17882 (m : Model) : m.v 26 = m.v 32 → m.v 224 = m.v 294 → False := by
  intro e e₂
  rw [perm028 m, perm035 m] at e
  rw [perm628 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 8) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c18442 (m : Model) : m.v 24 = m.v 41 → m.v 223 = m.v 376 → False := by
  intro e e₂
  rw [perm026 m, perm045 m] at e
  rw [perm726 m, perm745 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c18449 (m : Model) : m.v 223 = m.v 376 → m.v 224 = m.v 377 → False := by
  intro e e₂
  rw [perm726 m, perm745 m] at e
  rw [perm826 m, perm845 m] at e₂
  exact m.ord.injective.ne (by decide : (7 : Fin 9) ≠ 8) (one_anchor (m.hp 7) (m.hp 8) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c19739 (m : Model) : m.v 287 = m.v 467 → m.v 286 ≤ m.v 466 → False := by
  intro e alt
  rw [perm834 m, perm856 m] at e
  rw [perm734 m, perm756 m] at alt
  apply strict_cross (m.hp 7) (m.hp 8) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c19779 (m : Model) : m.v 296 = m.v 386 → m.v 295 ≤ m.v 385 → False := by
  intro e alt
  rw [perm835 m, perm846 m] at e
  rw [perm735 m, perm746 m] at alt
  apply strict_cross (m.hp 7) (m.hp 8) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c19832 (m : Model) : m.v 305 = m.v 377 → m.outer 2562 → m.v 41 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm836 m, perm845 m] at e
  rw [perm045 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 8) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c19839 (m : Model) : m.v 305 = m.v 377 → ¬ m.outer 2562 → m.v 304 ≤ m.v 376 → False := by
  intro e p alt
  rw [perm836 m, perm845 m] at e
  rw [perm736 m, perm745 m] at alt
  apply strict_cross (m.hp 7) (m.hp 8) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 8) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c19840 (m : Model) : m.v 33 = m.v 41 → m.v 114 = m.v 122 → False := by
  intro e e₂
  rw [perm036 m, perm045 m] at e
  rw [perm136 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 9) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c19852 (m : Model) : m.v 31 = m.v 52 → m.v 133 ≤ m.v 112 → False := by
  intro e alt
  rw [perm034 m, perm057 m] at e
  rw [perm157 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c19858 (m : Model) : m.v 112 = m.v 133 → m.v 31 ≤ m.v 52 → False := by
  intro e alt
  rw [perm134 m, perm157 m] at e
  rw [perm034 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c19879 (m : Model) : m.v 287 = m.v 476 → m.v 285 ≤ m.v 466 → False := by
  intro e alt
  rw [perm834 m, perm857 m] at e
  rw [perm634 m, perm657 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c19892 (m : Model) : m.v 32 = m.v 43 → m.v 124 ≤ m.v 113 → False := by
  intro e alt
  rw [perm035 m, perm047 m] at e
  rw [perm147 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 9) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c19919 (m : Model) : m.v 296 = m.v 395 → m.v 294 ≤ m.v 385 → False := by
  intro e alt
  rw [perm835 m, perm847 m] at e
  rw [perm635 m, perm647 m] at alt
  apply strict_cross (m.hp 6) (m.hp 8) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt


end RectangularCircumradii.Signed.Nine
