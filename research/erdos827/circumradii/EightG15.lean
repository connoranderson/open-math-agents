import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2927 (m : Model) : m.v 15 = m.v 84 → m.outer 167 → m.v 47 ≤ m.v 165 → False := by
  intro e p alt
  rw [perm107 m, perm124 m] at e
  rw [perm507 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2928 (m : Model) : m.v 15 = m.v 84 → ¬ m.outer 167 → m.v 165 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm107 m, perm124 m] at e
  rw [perm524 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2930 (m : Model) : m.v 15 = m.v 84 → ¬ m.outer 167 → m.v 166 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm107 m, perm124 m] at e
  rw [perm624 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2933 (m : Model) : m.v 31 = m.v 156 → m.outer 167 → m.v 84 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm307 m, perm324 m] at e
  rw [perm124 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2936 (m : Model) : m.v 31 = m.v 156 → ¬ m.outer 167 → m.v 165 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm307 m, perm324 m] at e
  rw [perm524 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2955 (m : Model) : m.v 15 = m.v 84 → m.v 31 = m.v 156 → False := by
  intro e e₂
  rw [perm107 m, perm124 m] at e
  rw [perm307 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2956 (m : Model) : m.v 15 = m.v 84 → m.v 47 = m.v 165 → False := by
  intro e e₂
  rw [perm107 m, perm124 m] at e
  rw [perm507 m, perm524 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2963 (m : Model) : m.v 10 = m.v 110 → m.v 238 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm156 m] at e
  rw [perm356 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c2989 (m : Model) : m.v 13 = m.v 86 → m.v 158 ≤ m.v 29 → False := by
  intro e alt
  rw [perm105 m, perm126 m] at e
  rw [perm326 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c3053 (m : Model) : m.v 10 = m.v 111 → m.v 239 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm157 m] at e
  rw [perm357 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c3079 (m : Model) : m.v 13 = m.v 87 → m.v 159 ≤ m.v 29 → False := by
  intro e alt
  rw [perm105 m, perm127 m] at e
  rw [perm327 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c3113 (m : Model) : m.v 31 = m.v 157 → m.outer 175 → m.v 85 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm307 m, perm325 m] at e
  rw [perm125 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3118 (m : Model) : m.v 31 = m.v 157 → ¬ m.outer 175 → m.v 174 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm307 m, perm325 m] at e
  rw [perm625 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3121 (m : Model) : m.v 39 = m.v 165 → m.outer 175 → m.v 85 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm407 m, perm425 m] at e
  rw [perm125 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3126 (m : Model) : m.v 39 = m.v 165 → ¬ m.outer 175 → m.v 174 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm407 m, perm425 m] at e
  rw [perm625 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3169 (m : Model) : m.v 14 = m.v 87 → m.v 159 ≤ m.v 30 → False := by
  intro e alt
  rw [perm106 m, perm127 m] at e
  rw [perm327 m, perm306 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 2)
  · exact alt

theorem c3203 (m : Model) : m.v 31 = m.v 158 → m.outer 183 → m.v 86 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm307 m, perm326 m] at e
  rw [perm126 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3208 (m : Model) : m.v 31 = m.v 158 → ¬ m.outer 183 → m.v 174 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm307 m, perm326 m] at e
  rw [perm526 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3233 (m : Model) : m.v 11 = m.v 101 → m.v 165 ≤ m.v 19 → False := by
  intro e alt
  rw [perm103 m, perm145 m] at e
  rw [perm245 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c3259 (m : Model) : m.v 12 = m.v 93 → m.v 157 ≤ m.v 20 → False := by
  intro e alt
  rw [perm104 m, perm135 m] at e
  rw [perm235 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c3270 (m : Model) : m.v 38 = m.v 238 → m.v 20 ≤ m.v 157 → False := by
  intro e alt
  rw [perm604 m, perm635 m] at e
  rw [perm204 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c3293 (m : Model) : m.v 21 = m.v 156 → m.outer 229 → m.v 92 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm134 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3298 (m : Model) : m.v 21 = m.v 156 → ¬ m.outer 229 → m.v 231 ≤ m.v 47 → False := by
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

theorem c3334 (m : Model) : m.v 29 = m.v 302 → m.v 19 ≤ m.v 166 → False := by
  intro e alt
  rw [perm503 m, perm546 m] at e
  rw [perm203 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c3360 (m : Model) : m.v 37 = m.v 238 → m.v 20 ≤ m.v 158 → False := by
  intro e alt
  rw [perm504 m, perm536 m] at e
  rw [perm204 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c3483 (m : Model) : m.v 47 = m.v 229 → m.outer 231 → m.v 156 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm507 m, perm534 m] at e
  rw [perm234 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3486 (m : Model) : m.v 47 = m.v 229 → ¬ m.outer 231 → m.v 230 ≤ m.v 55 → False := by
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

theorem c3514 (m : Model) : m.v 28 = m.v 302 → m.v 19 ≤ m.v 174 → False := by
  intro e alt
  rw [perm403 m, perm456 m] at e
  rw [perm203 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c3579 (m : Model) : m.v 55 = m.v 239 → m.outer 238 → m.v 93 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm706 m, perm735 m] at e
  rw [perm135 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3584 (m : Model) : m.v 55 = m.v 239 → ¬ m.outer 238 → m.v 38 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm706 m, perm735 m] at e
  rw [perm406 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3661 (m : Model) : m.v 39 = m.v 229 → m.outer 239 → m.v 93 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm407 m, perm435 m] at e
  rw [perm135 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3666 (m : Model) : m.v 39 = m.v 229 → ¬ m.outer 239 → m.v 238 ≤ m.v 55 → False := by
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

theorem c3680 (m : Model) : m.v 39 = m.v 229 → m.v 55 = m.v 238 → False := by
  intro e e₂
  rw [perm407 m, perm435 m] at e
  rw [perm607 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3711 (m : Model) : m.v 14 = m.v 95 → m.v 239 ≤ m.v 46 → False := by
  intro e alt
  rw [perm106 m, perm137 m] at e
  rw [perm537 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c3716 (m : Model) : m.v 22 = m.v 159 → m.v 239 ≤ m.v 46 → False := by
  intro e alt
  rw [perm206 m, perm237 m] at e
  rw [perm537 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 3)
  · exact alt

theorem c3743 (m : Model) : m.v 23 = m.v 158 → m.outer 247 → m.v 94 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm207 m, perm236 m] at e
  rw [perm136 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3748 (m : Model) : m.v 23 = m.v 158 → ¬ m.outer 247 → m.v 238 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm207 m, perm236 m] at e
  rw [perm536 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3770 (m : Model) : m.v 39 = m.v 230 → m.v 47 = m.v 238 → False := by
  intro e e₂
  rw [perm407 m, perm436 m] at e
  rw [perm507 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3869 (m : Model) : m.v 20 = m.v 175 → m.v 239 ≤ m.v 28 → False := by
  intro e alt
  rw [perm204 m, perm257 m] at e
  rw [perm357 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c3895 (m : Model) : m.v 21 = m.v 167 → m.v 231 ≤ m.v 29 → False := by
  intro e alt
  rw [perm205 m, perm247 m] at e
  rw [perm347 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c3931 (m : Model) : m.v 31 = m.v 229 → m.outer 303 → m.v 101 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm307 m, perm345 m] at e
  rw [perm145 m, perm107 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3936 (m : Model) : m.v 31 = m.v 229 → ¬ m.outer 303 → m.v 302 ≤ m.v 55 → False := by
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

theorem c4053 (m : Model) : m.v 29 = m.v 247 → m.v 13 ≤ m.v 119 → False := by
  intro e alt
  rw [perm305 m, perm367 m] at e
  rw [perm105 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c4070 (m : Model) : m.v 14 = m.v 111 → m.v 239 ≤ m.v 30 → False := by
  intro e alt
  rw [perm106 m, perm157 m] at e
  rw [perm357 m, perm306 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c4079 (m : Model) : m.v 30 = m.v 239 → m.v 14 ≤ m.v 111 → False := by
  intro e alt
  rw [perm306 m, perm357 m] at e
  rw [perm106 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c4086 (m : Model) : m.v 38 = m.v 303 → m.v 30 ≤ m.v 239 → False := by
  intro e alt
  rw [perm406 m, perm457 m] at e
  rw [perm306 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c4134 (m : Model) : m.v 10 = m.v 28 → m.v 230 ≤ m.v 86 → False := by
  intro e alt
  rw [perm012 m, perm034 m] at e
  rw [perm634 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4139 (m : Model) : m.v 85 = m.v 229 → m.v 230 ≤ m.v 86 → False := by
  intro e alt
  rw [perm512 m, perm534 m] at e
  rw [perm634 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4140 (m : Model) : m.v 85 = m.v 229 → m.v 231 ≤ m.v 87 → False := by
  intro e alt
  rw [perm512 m, perm534 m] at e
  rw [perm734 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4160 (m : Model) : m.v 11 = m.v 20 → m.v 166 ≤ m.v 94 → False := by
  intro e alt
  rw [perm013 m, perm024 m] at e
  rw [perm624 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4165 (m : Model) : m.v 93 = m.v 165 → m.v 166 ≤ m.v 94 → False := by
  intro e alt
  rw [perm513 m, perm524 m] at e
  rw [perm624 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4166 (m : Model) : m.v 93 = m.v 165 → m.v 167 ≤ m.v 95 → False := by
  intro e alt
  rw [perm513 m, perm524 m] at e
  rw [perm724 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4209 (m : Model) : m.v 103 = m.v 159 → m.outer 668 → m.v 19 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm714 m, perm723 m] at e
  rw [perm023 m, perm014 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4211 (m : Model) : m.v 103 = m.v 159 → m.outer 668 → m.v 157 ≤ m.v 101 → False := by
  intro e p alt
  rw [perm714 m, perm723 m] at e
  rw [perm523 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4212 (m : Model) : m.v 103 = m.v 159 → ¬ m.outer 668 → m.v 101 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm714 m, perm723 m] at e
  rw [perm514 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4213 (m : Model) : m.v 103 = m.v 159 → m.outer 668 → m.v 158 ≤ m.v 102 → False := by
  intro e p alt
  rw [perm714 m, perm723 m] at e
  rw [perm623 m, perm614 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4214 (m : Model) : m.v 103 = m.v 159 → ¬ m.outer 668 → m.v 102 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm714 m, perm723 m] at e
  rw [perm614 m, perm623 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4217 (m : Model) : m.v 12 = m.v 19 → m.v 103 = m.v 159 → False := by
  intro e e₂
  rw [perm014 m, perm023 m] at e
  rw [perm714 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4219 (m : Model) : m.v 101 = m.v 157 → m.v 103 = m.v 159 → False := by
  intro e e₂
  rw [perm514 m, perm523 m] at e
  rw [perm714 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4220 (m : Model) : m.v 102 = m.v 158 → m.v 103 = m.v 159 → False := by
  intro e e₂
  rw [perm614 m, perm623 m] at e
  rw [perm714 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4224 (m : Model) : m.v 10 = m.v 29 → m.v 238 ≤ m.v 86 → False := by
  intro e alt
  rw [perm012 m, perm035 m] at e
  rw [perm635 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4229 (m : Model) : m.v 84 = m.v 229 → m.v 238 ≤ m.v 86 → False := by
  intro e alt
  rw [perm412 m, perm435 m] at e
  rw [perm635 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4230 (m : Model) : m.v 84 = m.v 229 → m.v 239 ≤ m.v 87 → False := by
  intro e alt
  rw [perm412 m, perm435 m] at e
  rw [perm735 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4250 (m : Model) : m.v 11 = m.v 21 → m.v 174 ≤ m.v 94 → False := by
  intro e alt
  rw [perm013 m, perm025 m] at e
  rw [perm625 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4255 (m : Model) : m.v 92 = m.v 165 → m.v 174 ≤ m.v 94 → False := by
  intro e alt
  rw [perm413 m, perm425 m] at e
  rw [perm625 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4256 (m : Model) : m.v 92 = m.v 165 → m.v 175 ≤ m.v 95 → False := by
  intro e alt
  rw [perm413 m, perm425 m] at e
  rw [perm725 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4275 (m : Model) : m.v 13 = m.v 19 → m.outer 669 → m.v 101 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4280 (m : Model) : m.v 13 = m.v 19 → ¬ m.outer 669 → m.v 159 ≤ m.v 111 → False := by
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

theorem c4285 (m : Model) : m.v 101 = m.v 156 → m.outer 669 → m.v 110 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm415 m, perm423 m] at e
  rw [perm615 m, perm623 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4288 (m : Model) : m.v 101 = m.v 156 → ¬ m.outer 669 → m.v 159 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm415 m, perm423 m] at e
  rw [perm723 m, perm715 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt


end RectangularCircumradii.Signed.Eight
