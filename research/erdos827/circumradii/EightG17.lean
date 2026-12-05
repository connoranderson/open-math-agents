import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4849 (m : Model) : m.v 94 = m.v 157 → m.v 119 = m.v 175 → False := by
  intro e e₂
  rw [perm316 m, perm325 m] at e
  rw [perm716 m, perm725 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 7) (one_anchor (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4850 (m : Model) : m.v 102 = m.v 165 → m.v 119 = m.v 175 → False := by
  intro e e₂
  rw [perm416 m, perm425 m] at e
  rw [perm716 m, perm725 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4853 (m : Model) : m.v 10 = m.v 47 → m.v 239 ≤ m.v 83 → False := by
  intro e alt
  rw [perm012 m, perm057 m] at e
  rw [perm357 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4859 (m : Model) : m.v 83 = m.v 239 → m.v 303 ≤ m.v 84 → False := by
  intro e alt
  rw [perm312 m, perm357 m] at e
  rw [perm457 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4864 (m : Model) : m.v 84 = m.v 303 → m.v 83 ≤ m.v 239 → False := by
  intro e alt
  rw [perm412 m, perm457 m] at e
  rw [perm312 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4869 (m : Model) : m.v 86 = m.v 375 → m.v 83 ≤ m.v 239 → False := by
  intro e alt
  rw [perm612 m, perm657 m] at e
  rw [perm312 m, perm357 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c4885 (m : Model) : m.v 93 = m.v 159 → m.v 167 ≤ m.v 101 → False := by
  intro e alt
  rw [perm315 m, perm327 m] at e
  rw [perm427 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c4890 (m : Model) : m.v 101 = m.v 167 → m.v 93 ≤ m.v 159 → False := by
  intro e alt
  rw [perm415 m, perm427 m] at e
  rw [perm315 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c4895 (m : Model) : m.v 110 = m.v 183 → m.v 93 ≤ m.v 159 → False := by
  intro e alt
  rw [perm615 m, perm627 m] at e
  rw [perm315 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c4900 (m : Model) : m.v 93 = m.v 159 → m.v 101 = m.v 167 → False := by
  intro e e₂
  rw [perm315 m, perm327 m] at e
  rw [perm415 m, perm427 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4905 (m : Model) : m.v 15 = m.v 21 → m.outer 687 → m.v 95 ≤ m.v 157 → False := by
  intro e p alt
  rw [perm017 m, perm025 m] at e
  rw [perm317 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4907 (m : Model) : m.v 15 = m.v 21 → m.outer 687 → m.v 103 ≤ m.v 165 → False := by
  intro e p alt
  rw [perm017 m, perm025 m] at e
  rw [perm417 m, perm425 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4910 (m : Model) : m.v 15 = m.v 21 → ¬ m.outer 687 → m.v 174 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm017 m, perm025 m] at e
  rw [perm625 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4913 (m : Model) : m.v 95 = m.v 157 → m.outer 687 → m.v 21 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm317 m, perm325 m] at e
  rw [perm025 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4918 (m : Model) : m.v 95 = m.v 157 → ¬ m.outer 687 → m.v 174 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm317 m, perm325 m] at e
  rw [perm625 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4923 (m : Model) : m.v 103 = m.v 165 → m.outer 687 → m.v 157 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm417 m, perm425 m] at e
  rw [perm325 m, perm317 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4926 (m : Model) : m.v 103 = m.v 165 → ¬ m.outer 687 → m.v 174 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm417 m, perm425 m] at e
  rw [perm625 m, perm617 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4931 (m : Model) : m.v 119 = m.v 174 → m.outer 687 → m.v 157 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm617 m, perm625 m] at e
  rw [perm325 m, perm317 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4934 (m : Model) : m.v 119 = m.v 174 → ¬ m.outer 687 → m.v 103 ≤ m.v 165 → False := by
  intro e p alt
  rw [perm617 m, perm625 m] at e
  rw [perm417 m, perm425 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4935 (m : Model) : m.v 15 = m.v 21 → m.v 95 = m.v 157 → False := by
  intro e e₂
  rw [perm017 m, perm025 m] at e
  rw [perm317 m, perm325 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4938 (m : Model) : m.v 95 = m.v 157 → m.v 103 = m.v 165 → False := by
  intro e e₂
  rw [perm317 m, perm325 m] at e
  rw [perm417 m, perm425 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4939 (m : Model) : m.v 95 = m.v 157 → m.v 119 = m.v 174 → False := by
  intro e e₂
  rw [perm317 m, perm325 m] at e
  rw [perm617 m, perm625 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4940 (m : Model) : m.v 103 = m.v 165 → m.v 119 = m.v 174 → False := by
  intro e e₂
  rw [perm417 m, perm425 m] at e
  rw [perm617 m, perm625 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4950 (m : Model) : m.v 83 = m.v 247 → m.v 375 ≤ m.v 85 → False := by
  intro e alt
  rw [perm312 m, perm367 m] at e
  rw [perm567 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 6)
  · exact alt

theorem c4954 (m : Model) : m.v 84 = m.v 311 → m.v 83 ≤ m.v 247 → False := by
  intro e alt
  rw [perm412 m, perm467 m] at e
  rw [perm312 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 6)
  · exact alt

theorem c4959 (m : Model) : m.v 85 = m.v 375 → m.v 83 ≤ m.v 247 → False := by
  intro e alt
  rw [perm512 m, perm567 m] at e
  rw [perm312 m, perm367 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 6)
  · exact alt

theorem c4976 (m : Model) : m.v 94 = m.v 159 → m.v 175 ≤ m.v 110 → False := by
  intro e alt
  rw [perm316 m, perm327 m] at e
  rw [perm527 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 2)
  · exact alt

theorem c4985 (m : Model) : m.v 110 = m.v 175 → m.v 94 ≤ m.v 159 → False := by
  intro e alt
  rw [perm516 m, perm527 m] at e
  rw [perm316 m, perm327 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 2)
  · exact alt

theorem c4990 (m : Model) : m.v 94 = m.v 159 → m.v 102 = m.v 167 → False := by
  intro e e₂
  rw [perm316 m, perm327 m] at e
  rw [perm416 m, perm427 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4992 (m : Model) : m.v 102 = m.v 167 → m.v 110 = m.v 175 → False := by
  intro e e₂
  rw [perm416 m, perm427 m] at e
  rw [perm516 m, perm527 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5003 (m : Model) : m.v 95 = m.v 158 → m.outer 695 → m.v 22 ≤ m.v 15 → False := by
  intro e p alt
  rw [perm317 m, perm326 m] at e
  rw [perm026 m, perm017 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5005 (m : Model) : m.v 95 = m.v 158 → m.outer 695 → m.v 103 ≤ m.v 166 → False := by
  intro e p alt
  rw [perm317 m, perm326 m] at e
  rw [perm417 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5006 (m : Model) : m.v 95 = m.v 158 → ¬ m.outer 695 → m.v 166 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm317 m, perm326 m] at e
  rw [perm426 m, perm417 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5007 (m : Model) : m.v 95 = m.v 158 → m.outer 695 → m.v 111 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm317 m, perm326 m] at e
  rw [perm517 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5008 (m : Model) : m.v 95 = m.v 158 → ¬ m.outer 695 → m.v 174 ≤ m.v 111 → False := by
  intro e p alt
  rw [perm317 m, perm326 m] at e
  rw [perm526 m, perm517 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5014 (m : Model) : m.v 103 = m.v 166 → ¬ m.outer 695 → m.v 95 ≤ m.v 158 → False := by
  intro e p alt
  rw [perm417 m, perm426 m] at e
  rw [perm317 m, perm326 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5015 (m : Model) : m.v 103 = m.v 166 → m.outer 695 → m.v 111 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm417 m, perm426 m] at e
  rw [perm517 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5025 (m : Model) : m.v 15 = m.v 22 → m.v 95 = m.v 158 → False := by
  intro e e₂
  rw [perm017 m, perm026 m] at e
  rw [perm317 m, perm326 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5028 (m : Model) : m.v 95 = m.v 158 → m.v 103 = m.v 166 → False := by
  intro e e₂
  rw [perm317 m, perm326 m] at e
  rw [perm417 m, perm426 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5029 (m : Model) : m.v 95 = m.v 158 → m.v 111 = m.v 174 → False := by
  intro e e₂
  rw [perm317 m, perm326 m] at e
  rw [perm517 m, perm526 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5030 (m : Model) : m.v 103 = m.v 166 → m.v 111 = m.v 174 → False := by
  intro e e₂
  rw [perm417 m, perm426 m] at e
  rw [perm517 m, perm526 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5033 (m : Model) : m.v 11 = m.v 37 → m.v 165 ≤ m.v 83 → False := by
  intro e alt
  rw [perm013 m, perm045 m] at e
  rw [perm245 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5044 (m : Model) : m.v 94 = m.v 302 → m.v 83 ≤ m.v 165 → False := by
  intro e alt
  rw [perm613 m, perm645 m] at e
  rw [perm213 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5045 (m : Model) : m.v 94 = m.v 302 → m.v 303 ≤ m.v 95 → False := by
  intro e alt
  rw [perm613 m, perm645 m] at e
  rw [perm745 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5059 (m : Model) : m.v 12 = m.v 29 → m.v 157 ≤ m.v 84 → False := by
  intro e alt
  rw [perm014 m, perm035 m] at e
  rw [perm235 m, perm214 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5071 (m : Model) : m.v 102 = m.v 238 → m.v 239 ≤ m.v 103 → False := by
  intro e alt
  rw [perm614 m, perm635 m] at e
  rw [perm735 m, perm714 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5104 (m : Model) : m.v 110 = m.v 230 → ¬ m.outer 741 → m.v 85 ≤ m.v 156 → False := by
  intro e p alt
  rw [perm615 m, perm634 m] at e
  rw [perm215 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5105 (m : Model) : m.v 110 = m.v 230 → m.outer 741 → m.v 111 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm615 m, perm634 m] at e
  rw [perm715 m, perm734 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5113 (m : Model) : m.v 111 = m.v 231 → m.outer 741 → m.v 230 ≤ m.v 110 → False := by
  intro e p alt
  rw [perm715 m, perm734 m] at e
  rw [perm634 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5114 (m : Model) : m.v 111 = m.v 231 → ¬ m.outer 741 → m.v 110 ≤ m.v 230 → False := by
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

theorem c5119 (m : Model) : m.v 85 = m.v 156 → m.v 111 = m.v 231 → False := by
  intro e e₂
  rw [perm215 m, perm234 m] at e
  rw [perm715 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5120 (m : Model) : m.v 110 = m.v 230 → m.v 111 = m.v 231 → False := by
  intro e e₂
  rw [perm615 m, perm634 m] at e
  rw [perm715 m, perm734 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5134 (m : Model) : m.v 93 = m.v 302 → m.v 83 ≤ m.v 166 → False := by
  intro e alt
  rw [perm513 m, perm546 m] at e
  rw [perm213 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5160 (m : Model) : m.v 101 = m.v 238 → m.v 84 ≤ m.v 158 → False := by
  intro e alt
  rw [perm514 m, perm536 m] at e
  rw [perm214 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5208 (m : Model) : m.v 86 = m.v 156 → m.v 110 = m.v 229 → False := by
  intro e e₂
  rw [perm216 m, perm234 m] at e
  rw [perm516 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5213 (m : Model) : m.v 11 = m.v 39 → m.v 167 ≤ m.v 83 → False := by
  intro e alt
  rw [perm013 m, perm047 m] at e
  rw [perm247 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5224 (m : Model) : m.v 93 = m.v 303 → m.v 83 ≤ m.v 167 → False := by
  intro e alt
  rw [perm513 m, perm547 m] at e
  rw [perm213 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5229 (m : Model) : m.v 94 = m.v 311 → m.v 83 ≤ m.v 167 → False := by
  intro e alt
  rw [perm613 m, perm647 m] at e
  rw [perm213 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c5239 (m : Model) : m.v 12 = m.v 31 → m.v 159 ≤ m.v 84 → False := by
  intro e alt
  rw [perm014 m, perm037 m] at e
  rw [perm237 m, perm214 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5250 (m : Model) : m.v 101 = m.v 239 → m.v 84 ≤ m.v 159 → False := by
  intro e alt
  rw [perm514 m, perm537 m] at e
  rw [perm214 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5255 (m : Model) : m.v 102 = m.v 247 → m.v 84 ≤ m.v 159 → False := by
  intro e alt
  rw [perm614 m, perm637 m] at e
  rw [perm214 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c5298 (m : Model) : m.v 87 = m.v 156 → m.v 111 = m.v 229 → False := by
  intro e e₂
  rw [perm217 m, perm234 m] at e
  rw [perm517 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5303 (m : Model) : m.v 11 = m.v 46 → m.v 174 ≤ m.v 83 → False := by
  intro e alt
  rw [perm013 m, perm056 m] at e
  rw [perm256 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5314 (m : Model) : m.v 92 = m.v 302 → m.v 83 ≤ m.v 174 → False := by
  intro e alt
  rw [perm413 m, perm456 m] at e
  rw [perm213 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c5329 (m : Model) : m.v 13 = m.v 30 → m.v 158 ≤ m.v 85 → False := by
  intro e alt
  rw [perm015 m, perm036 m] at e
  rw [perm236 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5340 (m : Model) : m.v 101 = m.v 230 → m.v 85 ≤ m.v 158 → False := by
  intro e alt
  rw [perm415 m, perm436 m] at e
  rw [perm215 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c5365 (m : Model) : m.v 86 = m.v 157 → m.outer 750 → m.v 102 ≤ m.v 229 → False := by
  intro e p alt
  rw [perm216 m, perm235 m] at e
  rw [perm416 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5368 (m : Model) : m.v 86 = m.v 157 → ¬ m.outer 750 → m.v 239 ≤ m.v 119 → False := by
  intro e p alt
  rw [perm216 m, perm235 m] at e
  rw [perm735 m, perm716 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5388 (m : Model) : m.v 86 = m.v 157 → m.v 102 = m.v 229 → False := by
  intro e e₂
  rw [perm216 m, perm235 m] at e
  rw [perm416 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5399 (m : Model) : m.v 83 = m.v 175 → m.v 303 ≤ m.v 92 → False := by
  intro e alt
  rw [perm213 m, perm257 m] at e
  rw [perm457 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt


end RectangularCircumradii.Signed.Eight
