import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4294 (m : Model) : m.v 110 = m.v 158 → ¬ m.outer 669 → m.v 101 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm615 m, perm623 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4295 (m : Model) : m.v 110 = m.v 158 → m.outer 669 → m.v 111 ≤ m.v 159 → False := by
  intro e p alt
  rw [perm615 m, perm623 m] at e
  rw [perm715 m, perm723 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4301 (m : Model) : m.v 111 = m.v 159 → m.outer 669 → m.v 156 ≤ m.v 101 → False := by
  intro e p alt
  rw [perm715 m, perm723 m] at e
  rw [perm423 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4302 (m : Model) : m.v 111 = m.v 159 → ¬ m.outer 669 → m.v 101 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm715 m, perm723 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4303 (m : Model) : m.v 111 = m.v 159 → m.outer 669 → m.v 158 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm715 m, perm723 m] at e
  rw [perm623 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4304 (m : Model) : m.v 111 = m.v 159 → ¬ m.outer 669 → m.v 110 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm715 m, perm723 m] at e
  rw [perm615 m, perm623 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4305 (m : Model) : m.v 13 = m.v 19 → m.v 101 = m.v 156 → False := by
  intro e e₂
  rw [perm015 m, perm023 m] at e
  rw [perm415 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4308 (m : Model) : m.v 101 = m.v 156 → m.v 110 = m.v 158 → False := by
  intro e e₂
  rw [perm415 m, perm423 m] at e
  rw [perm615 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4309 (m : Model) : m.v 101 = m.v 156 → m.v 111 = m.v 159 → False := by
  intro e e₂
  rw [perm415 m, perm423 m] at e
  rw [perm715 m, perm723 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4314 (m : Model) : m.v 10 = m.v 30 → m.v 238 ≤ m.v 85 → False := by
  intro e alt
  rw [perm012 m, perm036 m] at e
  rw [perm536 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4340 (m : Model) : m.v 11 = m.v 22 → m.v 174 ≤ m.v 93 → False := by
  intro e alt
  rw [perm013 m, perm026 m] at e
  rw [perm526 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4350 (m : Model) : m.v 93 = m.v 174 → m.v 92 ≤ m.v 166 → False := by
  intro e alt
  rw [perm513 m, perm526 m] at e
  rw [perm413 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4404 (m : Model) : m.v 10 = m.v 31 → m.v 239 ≤ m.v 85 → False := by
  intro e alt
  rw [perm012 m, perm037 m] at e
  rw [perm537 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4409 (m : Model) : m.v 84 = m.v 231 → m.v 239 ≤ m.v 85 → False := by
  intro e alt
  rw [perm412 m, perm437 m] at e
  rw [perm537 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4414 (m : Model) : m.v 85 = m.v 239 → m.v 84 ≤ m.v 231 → False := by
  intro e alt
  rw [perm512 m, perm537 m] at e
  rw [perm412 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4419 (m : Model) : m.v 86 = m.v 247 → m.v 84 ≤ m.v 231 → False := by
  intro e alt
  rw [perm612 m, perm637 m] at e
  rw [perm412 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c4430 (m : Model) : m.v 11 = m.v 23 → m.v 175 ≤ m.v 93 → False := by
  intro e alt
  rw [perm013 m, perm027 m] at e
  rw [perm527 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4435 (m : Model) : m.v 92 = m.v 167 → m.v 175 ≤ m.v 93 → False := by
  intro e alt
  rw [perm413 m, perm427 m] at e
  rw [perm527 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4440 (m : Model) : m.v 93 = m.v 175 → m.v 92 ≤ m.v 167 → False := by
  intro e alt
  rw [perm513 m, perm527 m] at e
  rw [perm413 m, perm427 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4445 (m : Model) : m.v 94 = m.v 183 → m.v 92 ≤ m.v 167 → False := by
  intro e alt
  rw [perm613 m, perm627 m] at e
  rw [perm413 m, perm427 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c4457 (m : Model) : m.v 15 = m.v 19 → m.outer 671 → m.v 111 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm017 m, perm023 m] at e
  rw [perm517 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4460 (m : Model) : m.v 15 = m.v 19 → ¬ m.outer 671 → m.v 158 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm017 m, perm023 m] at e
  rw [perm623 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4473 (m : Model) : m.v 111 = m.v 157 → m.outer 671 → m.v 156 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm517 m, perm523 m] at e
  rw [perm423 m, perm417 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4476 (m : Model) : m.v 111 = m.v 157 → ¬ m.outer 671 → m.v 158 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm517 m, perm523 m] at e
  rw [perm623 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4486 (m : Model) : m.v 15 = m.v 19 → m.v 111 = m.v 157 → False := by
  intro e e₂
  rw [perm017 m, perm023 m] at e
  rw [perm517 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4488 (m : Model) : m.v 103 = m.v 156 → m.v 111 = m.v 157 → False := by
  intro e e₂
  rw [perm417 m, perm423 m] at e
  rw [perm517 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4493 (m : Model) : m.v 10 = m.v 37 → m.v 229 ≤ m.v 83 → False := by
  intro e alt
  rw [perm012 m, perm045 m] at e
  rw [perm345 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4500 (m : Model) : m.v 83 = m.v 229 → m.v 303 ≤ m.v 87 → False := by
  intro e alt
  rw [perm312 m, perm345 m] at e
  rw [perm745 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4519 (m : Model) : m.v 12 = m.v 21 → m.v 157 ≤ m.v 92 → False := by
  intro e alt
  rw [perm014 m, perm025 m] at e
  rw [perm325 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4526 (m : Model) : m.v 92 = m.v 157 → m.v 175 ≤ m.v 103 → False := by
  intro e alt
  rw [perm314 m, perm325 m] at e
  rw [perm725 m, perm714 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4545 (m : Model) : m.v 13 = m.v 20 → m.outer 677 → m.v 93 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4550 (m : Model) : m.v 13 = m.v 20 → ¬ m.outer 677 → m.v 167 ≤ m.v 111 → False := by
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

theorem c4553 (m : Model) : m.v 93 = m.v 156 → m.outer 677 → m.v 20 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm315 m, perm324 m] at e
  rw [perm024 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4558 (m : Model) : m.v 93 = m.v 156 → ¬ m.outer 677 → m.v 167 ≤ m.v 111 → False := by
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

theorem c4572 (m : Model) : m.v 111 = m.v 167 → ¬ m.outer 677 → m.v 93 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm715 m, perm724 m] at e
  rw [perm315 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4573 (m : Model) : m.v 111 = m.v 167 → m.outer 677 → m.v 166 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm715 m, perm724 m] at e
  rw [perm624 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4575 (m : Model) : m.v 13 = m.v 20 → m.v 93 = m.v 156 → False := by
  intro e e₂
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4577 (m : Model) : m.v 13 = m.v 20 → m.v 111 = m.v 167 → False := by
  intro e e₂
  rw [perm015 m, perm024 m] at e
  rw [perm715 m, perm724 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 7) (one_anchor (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4578 (m : Model) : m.v 93 = m.v 156 → m.v 110 = m.v 166 → False := by
  intro e e₂
  rw [perm315 m, perm324 m] at e
  rw [perm615 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4580 (m : Model) : m.v 110 = m.v 166 → m.v 111 = m.v 167 → False := by
  intro e e₂
  rw [perm615 m, perm624 m] at e
  rw [perm715 m, perm724 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4583 (m : Model) : m.v 10 = m.v 38 → m.v 230 ≤ m.v 83 → False := by
  intro e alt
  rw [perm012 m, perm046 m] at e
  rw [perm346 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4609 (m : Model) : m.v 12 = m.v 22 → m.v 158 ≤ m.v 92 → False := by
  intro e alt
  rw [perm014 m, perm026 m] at e
  rw [perm326 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4653 (m : Model) : m.v 110 = m.v 165 → m.outer 678 → m.v 156 ≤ m.v 94 → False := by
  intro e p alt
  rw [perm516 m, perm524 m] at e
  rw [perm324 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4656 (m : Model) : m.v 110 = m.v 165 → ¬ m.outer 678 → m.v 167 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm516 m, perm524 m] at e
  rw [perm724 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4673 (m : Model) : m.v 10 = m.v 39 → m.v 231 ≤ m.v 83 → False := by
  intro e alt
  rw [perm012 m, perm047 m] at e
  rw [perm347 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4679 (m : Model) : m.v 83 = m.v 231 → m.v 303 ≤ m.v 85 → False := by
  intro e alt
  rw [perm312 m, perm347 m] at e
  rw [perm547 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4684 (m : Model) : m.v 85 = m.v 303 → m.v 83 ≤ m.v 231 → False := by
  intro e alt
  rw [perm512 m, perm547 m] at e
  rw [perm312 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4689 (m : Model) : m.v 86 = m.v 311 → m.v 83 ≤ m.v 231 → False := by
  intro e alt
  rw [perm612 m, perm647 m] at e
  rw [perm312 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c4699 (m : Model) : m.v 12 = m.v 23 → m.v 159 ≤ m.v 92 → False := by
  intro e alt
  rw [perm014 m, perm027 m] at e
  rw [perm327 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4705 (m : Model) : m.v 92 = m.v 159 → m.v 175 ≤ m.v 101 → False := by
  intro e alt
  rw [perm314 m, perm327 m] at e
  rw [perm527 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4710 (m : Model) : m.v 101 = m.v 175 → m.v 92 ≤ m.v 159 → False := by
  intro e alt
  rw [perm514 m, perm527 m] at e
  rw [perm314 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4715 (m : Model) : m.v 102 = m.v 183 → m.v 92 ≤ m.v 159 → False := by
  intro e alt
  rw [perm614 m, perm627 m] at e
  rw [perm314 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c4726 (m : Model) : m.v 15 = m.v 20 → ¬ m.outer 679 → m.v 156 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm017 m, perm024 m] at e
  rw [perm324 m, perm317 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4729 (m : Model) : m.v 15 = m.v 20 → m.outer 679 → m.v 119 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm017 m, perm024 m] at e
  rw [perm617 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4733 (m : Model) : m.v 95 = m.v 156 → m.outer 679 → m.v 20 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm317 m, perm324 m] at e
  rw [perm024 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4736 (m : Model) : m.v 95 = m.v 156 → ¬ m.outer 679 → m.v 165 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm317 m, perm324 m] at e
  rw [perm524 m, perm517 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4743 (m : Model) : m.v 111 = m.v 165 → m.outer 679 → m.v 156 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm517 m, perm524 m] at e
  rw [perm324 m, perm317 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4746 (m : Model) : m.v 111 = m.v 165 → ¬ m.outer 679 → m.v 166 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm517 m, perm524 m] at e
  rw [perm624 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4763 (m : Model) : m.v 10 = m.v 46 → m.v 238 ≤ m.v 83 → False := by
  intro e alt
  rw [perm012 m, perm056 m] at e
  rw [perm356 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4789 (m : Model) : m.v 13 = m.v 22 → m.v 158 ≤ m.v 93 → False := by
  intro e alt
  rw [perm015 m, perm026 m] at e
  rw [perm326 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c4815 (m : Model) : m.v 14 = m.v 21 → m.outer 686 → m.v 94 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm016 m, perm025 m] at e
  rw [perm316 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4820 (m : Model) : m.v 14 = m.v 21 → ¬ m.outer 686 → m.v 175 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm016 m, perm025 m] at e
  rw [perm725 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4825 (m : Model) : m.v 94 = m.v 157 → m.outer 686 → m.v 102 ≤ m.v 165 → False := by
  intro e p alt
  rw [perm316 m, perm325 m] at e
  rw [perm416 m, perm425 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4828 (m : Model) : m.v 94 = m.v 157 → ¬ m.outer 686 → m.v 175 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm316 m, perm325 m] at e
  rw [perm725 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4833 (m : Model) : m.v 102 = m.v 165 → m.outer 686 → m.v 157 ≤ m.v 94 → False := by
  intro e p alt
  rw [perm416 m, perm425 m] at e
  rw [perm325 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4836 (m : Model) : m.v 102 = m.v 165 → ¬ m.outer 686 → m.v 175 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm416 m, perm425 m] at e
  rw [perm725 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4839 (m : Model) : m.v 119 = m.v 175 → m.outer 686 → m.v 21 ≤ m.v 14 → False := by
  intro e p alt
  rw [perm716 m, perm725 m] at e
  rw [perm025 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4841 (m : Model) : m.v 119 = m.v 175 → m.outer 686 → m.v 157 ≤ m.v 94 → False := by
  intro e p alt
  rw [perm716 m, perm725 m] at e
  rw [perm325 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4842 (m : Model) : m.v 119 = m.v 175 → ¬ m.outer 686 → m.v 94 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm716 m, perm725 m] at e
  rw [perm316 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4843 (m : Model) : m.v 119 = m.v 175 → m.outer 686 → m.v 165 ≤ m.v 102 → False := by
  intro e p alt
  rw [perm716 m, perm725 m] at e
  rw [perm425 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt


end RectangularCircumradii.Signed.Eight
