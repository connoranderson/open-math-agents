import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1218 (m : Model) : m.v 29 = m.v 83 → ¬ m.outer 85 → m.v 86 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm612 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1219 (m : Model) : m.v 29 = m.v 83 → m.outer 85 → m.v 47 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm705 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1220 (m : Model) : m.v 29 = m.v 83 → ¬ m.outer 85 → m.v 87 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm712 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1232 (m : Model) : m.v 46 = m.v 86 → ¬ m.outer 85 → m.v 29 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm605 m, perm612 m] at e
  rw [perm305 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1235 (m : Model) : m.v 46 = m.v 86 → m.outer 85 → m.v 47 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm605 m, perm612 m] at e
  rw [perm705 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1239 (m : Model) : m.v 47 = m.v 87 → m.outer 85 → m.v 83 ≤ m.v 29 → False := by
  intro e p alt
  rw [perm705 m, perm712 m] at e
  rw [perm312 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1242 (m : Model) : m.v 47 = m.v 87 → ¬ m.outer 85 → m.v 37 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm705 m, perm712 m] at e
  rw [perm405 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1243 (m : Model) : m.v 47 = m.v 87 → m.outer 85 → m.v 86 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm705 m, perm712 m] at e
  rw [perm612 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1246 (m : Model) : m.v 29 = m.v 83 → m.v 46 = m.v 86 → False := by
  intro e e₂
  rw [perm305 m, perm312 m] at e
  rw [perm605 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1247 (m : Model) : m.v 29 = m.v 83 → m.v 47 = m.v 87 → False := by
  intro e e₂
  rw [perm305 m, perm312 m] at e
  rw [perm705 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 7) (one_anchor (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1250 (m : Model) : m.v 46 = m.v 86 → m.v 47 = m.v 87 → False := by
  intro e e₂
  rw [perm605 m, perm612 m] at e
  rw [perm705 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1254 (m : Model) : m.v 11 = m.v 158 → m.v 174 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm326 m] at e
  rw [perm526 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1259 (m : Model) : m.v 12 = m.v 166 → m.v 174 ≤ m.v 13 → False := by
  intro e alt
  rw [perm401 m, perm426 m] at e
  rw [perm526 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1260 (m : Model) : m.v 12 = m.v 166 → m.v 183 ≤ m.v 15 → False := by
  intro e alt
  rw [perm401 m, perm426 m] at e
  rw [perm726 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1265 (m : Model) : m.v 13 = m.v 174 → m.v 183 ≤ m.v 15 → False := by
  intro e alt
  rw [perm501 m, perm526 m] at e
  rw [perm726 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1280 (m : Model) : m.v 19 = m.v 94 → m.v 110 ≤ m.v 21 → False := by
  intro e alt
  rw [perm302 m, perm316 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1285 (m : Model) : m.v 20 = m.v 102 → m.v 110 ≤ m.v 21 → False := by
  intro e alt
  rw [perm402 m, perm416 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1286 (m : Model) : m.v 20 = m.v 102 → m.v 119 ≤ m.v 23 → False := by
  intro e alt
  rw [perm402 m, perm416 m] at e
  rw [perm716 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1291 (m : Model) : m.v 21 = m.v 110 → m.v 119 ≤ m.v 23 → False := by
  intro e alt
  rw [perm502 m, perm516 m] at e
  rw [perm716 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1344 (m : Model) : m.v 11 = m.v 159 → m.v 175 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm327 m] at e
  rw [perm527 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1349 (m : Model) : m.v 12 = m.v 167 → m.v 175 ≤ m.v 13 → False := by
  intro e alt
  rw [perm401 m, perm427 m] at e
  rw [perm527 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1350 (m : Model) : m.v 12 = m.v 167 → m.v 183 ≤ m.v 14 → False := by
  intro e alt
  rw [perm401 m, perm427 m] at e
  rw [perm627 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1375 (m : Model) : m.v 20 = m.v 103 → m.v 111 ≤ m.v 21 → False := by
  intro e alt
  rw [perm402 m, perm417 m] at e
  rw [perm517 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1376 (m : Model) : m.v 20 = m.v 103 → m.v 119 ≤ m.v 22 → False := by
  intro e alt
  rw [perm402 m, perm417 m] at e
  rw [perm617 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1381 (m : Model) : m.v 21 = m.v 111 → m.v 119 ≤ m.v 22 → False := by
  intro e alt
  rw [perm502 m, perm517 m] at e
  rw [perm617 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1404 (m : Model) : m.v 39 = m.v 84 → ¬ m.outer 87 → m.v 31 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm407 m, perm412 m] at e
  rw [perm307 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1405 (m : Model) : m.v 39 = m.v 84 → m.outer 87 → m.v 47 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm407 m, perm412 m] at e
  rw [perm507 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1412 (m : Model) : m.v 47 = m.v 85 → ¬ m.outer 87 → m.v 31 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm507 m, perm512 m] at e
  rw [perm307 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1413 (m : Model) : m.v 47 = m.v 85 → m.outer 87 → m.v 84 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm507 m, perm512 m] at e
  rw [perm412 m, perm407 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1414 (m : Model) : m.v 47 = m.v 85 → ¬ m.outer 87 → m.v 39 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm507 m, perm512 m] at e
  rw [perm407 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1415 (m : Model) : m.v 47 = m.v 85 → m.outer 87 → m.v 55 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm507 m, perm512 m] at e
  rw [perm607 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1428 (m : Model) : m.v 39 = m.v 84 → m.v 47 = m.v 85 → False := by
  intro e e₂
  rw [perm407 m, perm412 m] at e
  rw [perm507 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1429 (m : Model) : m.v 39 = m.v 84 → m.v 55 = m.v 86 → False := by
  intro e e₂
  rw [perm407 m, perm412 m] at e
  rw [perm607 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1430 (m : Model) : m.v 47 = m.v 85 → m.v 55 = m.v 86 → False := by
  intro e e₂
  rw [perm507 m, perm512 m] at e
  rw [perm607 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1434 (m : Model) : m.v 10 = m.v 156 → m.v 230 ≤ m.v 14 → False := by
  intro e alt
  rw [perm201 m, perm234 m] at e
  rw [perm634 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c1440 (m : Model) : m.v 13 = m.v 229 → m.v 231 ≤ m.v 15 → False := by
  intro e alt
  rw [perm501 m, perm534 m] at e
  rw [perm734 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c1460 (m : Model) : m.v 19 = m.v 84 → m.v 102 ≤ m.v 30 → False := by
  intro e alt
  rw [perm203 m, perm214 m] at e
  rw [perm614 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1466 (m : Model) : m.v 29 = m.v 101 → m.v 103 ≤ m.v 31 → False := by
  intro e alt
  rw [perm503 m, perm514 m] at e
  rw [perm714 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1471 (m : Model) : m.v 30 = m.v 102 → m.v 103 ≤ m.v 31 → False := by
  intro e alt
  rw [perm603 m, perm614 m] at e
  rw [perm714 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1485 (m : Model) : m.v 20 = m.v 83 → m.outer 92 → m.v 37 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm204 m, perm213 m] at e
  rw [perm504 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1490 (m : Model) : m.v 20 = m.v 83 → ¬ m.outer 92 → m.v 95 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm204 m, perm213 m] at e
  rw [perm713 m, perm704 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1493 (m : Model) : m.v 37 = m.v 93 → m.outer 92 → m.v 83 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm504 m, perm513 m] at e
  rw [perm213 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1498 (m : Model) : m.v 37 = m.v 93 → ¬ m.outer 92 → m.v 95 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm504 m, perm513 m] at e
  rw [perm713 m, perm704 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1515 (m : Model) : m.v 20 = m.v 83 → m.v 37 = m.v 93 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm504 m, perm513 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1516 (m : Model) : m.v 20 = m.v 83 → m.v 38 = m.v 94 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm604 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1519 (m : Model) : m.v 37 = m.v 93 → m.v 39 = m.v 95 → False := by
  intro e e₂
  rw [perm504 m, perm513 m] at e
  rw [perm704 m, perm713 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1524 (m : Model) : m.v 10 = m.v 157 → m.v 238 ≤ m.v 14 → False := by
  intro e alt
  rw [perm201 m, perm235 m] at e
  rw [perm635 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c1529 (m : Model) : m.v 12 = m.v 229 → m.v 238 ≤ m.v 14 → False := by
  intro e alt
  rw [perm401 m, perm435 m] at e
  rw [perm635 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c1530 (m : Model) : m.v 12 = m.v 229 → m.v 239 ≤ m.v 15 → False := by
  intro e alt
  rw [perm401 m, perm435 m] at e
  rw [perm735 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c1550 (m : Model) : m.v 19 = m.v 85 → m.v 110 ≤ m.v 30 → False := by
  intro e alt
  rw [perm203 m, perm215 m] at e
  rw [perm615 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1555 (m : Model) : m.v 28 = m.v 101 → m.v 110 ≤ m.v 30 → False := by
  intro e alt
  rw [perm403 m, perm415 m] at e
  rw [perm615 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1556 (m : Model) : m.v 28 = m.v 101 → m.v 111 ≤ m.v 31 → False := by
  intro e alt
  rw [perm403 m, perm415 m] at e
  rw [perm715 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1570 (m : Model) : m.v 28 = m.v 101 → m.v 30 = m.v 110 → False := by
  intro e e₂
  rw [perm403 m, perm415 m] at e
  rw [perm603 m, perm615 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1575 (m : Model) : m.v 21 = m.v 83 → m.outer 93 → m.v 37 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm405 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1578 (m : Model) : m.v 21 = m.v 83 → ¬ m.outer 93 → m.v 94 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm613 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1580 (m : Model) : m.v 21 = m.v 83 → ¬ m.outer 93 → m.v 95 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm713 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1583 (m : Model) : m.v 37 = m.v 92 → m.outer 93 → m.v 83 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm213 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1588 (m : Model) : m.v 37 = m.v 92 → ¬ m.outer 93 → m.v 95 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm713 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1591 (m : Model) : m.v 46 = m.v 94 → m.outer 93 → m.v 83 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm605 m, perm613 m] at e
  rw [perm213 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1592 (m : Model) : m.v 46 = m.v 94 → ¬ m.outer 93 → m.v 21 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm605 m, perm613 m] at e
  rw [perm205 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1594 (m : Model) : m.v 46 = m.v 94 → ¬ m.outer 93 → m.v 37 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm605 m, perm613 m] at e
  rw [perm405 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1595 (m : Model) : m.v 46 = m.v 94 → m.outer 93 → m.v 47 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm605 m, perm613 m] at e
  rw [perm705 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1599 (m : Model) : m.v 47 = m.v 95 → m.outer 93 → m.v 83 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm705 m, perm713 m] at e
  rw [perm213 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1602 (m : Model) : m.v 47 = m.v 95 → ¬ m.outer 93 → m.v 37 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm705 m, perm713 m] at e
  rw [perm405 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1603 (m : Model) : m.v 47 = m.v 95 → m.outer 93 → m.v 94 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm705 m, perm713 m] at e
  rw [perm613 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1605 (m : Model) : m.v 21 = m.v 83 → m.v 37 = m.v 92 → False := by
  intro e e₂
  rw [perm205 m, perm213 m] at e
  rw [perm405 m, perm413 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1607 (m : Model) : m.v 21 = m.v 83 → m.v 47 = m.v 95 → False := by
  intro e e₂
  rw [perm205 m, perm213 m] at e
  rw [perm705 m, perm713 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1609 (m : Model) : m.v 37 = m.v 92 → m.v 47 = m.v 95 → False := by
  intro e e₂
  rw [perm405 m, perm413 m] at e
  rw [perm705 m, perm713 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1610 (m : Model) : m.v 46 = m.v 94 → m.v 47 = m.v 95 → False := by
  intro e e₂
  rw [perm605 m, perm613 m] at e
  rw [perm705 m, perm713 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1614 (m : Model) : m.v 10 = m.v 158 → m.v 238 ≤ m.v 13 → False := by
  intro e alt
  rw [perm201 m, perm236 m] at e
  rw [perm536 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt


end RectangularCircumradii.Signed.Eight
