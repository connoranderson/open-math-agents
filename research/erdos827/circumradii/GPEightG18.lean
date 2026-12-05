import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2756 (m : Model) : m.v 31 = m.v 87 → m.outer 83 → m.v 84 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2757 (m : Model) : m.v 31 = m.v 87 → ¬ m.outer 83 → m.v 28 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2760 (m : Model) : m.v 31 = m.v 87 → m.outer 83 → m.v 86 ≤ m.v 30 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm612 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2762 (m : Model) : m.v 28 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm503 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2765 (m : Model) : m.v 29 = m.v 85 → m.v 30 = m.v 86 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm603 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2766 (m : Model) : m.v 29 = m.v 85 → m.v 31 = m.v 87 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2767 (m : Model) : m.v 30 = m.v 86 → m.v 31 = m.v 87 → False := by
  intro e e₂
  rw [perm603 m, perm612 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2777 (m : Model) : m.v 13 = m.v 165 → m.v 167 ≤ m.v 15 → False := by
  intro e alt
  rw [perm501 m, perm524 m] at e
  rw [perm724 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2782 (m : Model) : m.v 14 = m.v 166 → m.v 167 ≤ m.v 15 → False := by
  intro e alt
  rw [perm601 m, perm624 m] at e
  rw [perm724 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2803 (m : Model) : m.v 21 = m.v 101 → m.v 103 ≤ m.v 23 → False := by
  intro e alt
  rw [perm502 m, perm514 m] at e
  rw [perm714 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2808 (m : Model) : m.v 22 = m.v 102 → m.v 103 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm614 m] at e
  rw [perm714 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2831 (m : Model) : m.v 37 = m.v 85 → ¬ m.outer 84 → m.v 28 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm304 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2832 (m : Model) : m.v 37 = m.v 85 → m.outer 84 → m.v 38 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm604 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2838 (m : Model) : m.v 38 = m.v 86 → m.outer 84 → m.v 83 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm604 m, perm612 m] at e
  rw [perm312 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2841 (m : Model) : m.v 38 = m.v 86 → ¬ m.outer 84 → m.v 37 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm604 m, perm612 m] at e
  rw [perm504 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2842 (m : Model) : m.v 38 = m.v 86 → m.outer 84 → m.v 39 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm604 m, perm612 m] at e
  rw [perm704 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2852 (m : Model) : m.v 28 = m.v 83 → m.v 37 = m.v 85 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm504 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2857 (m : Model) : m.v 38 = m.v 86 → m.v 39 = m.v 87 → False := by
  intro e e₂
  rw [perm604 m, perm612 m] at e
  rw [perm704 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2860 (m : Model) : m.v 11 = m.v 157 → m.v 165 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm325 m] at e
  rw [perm425 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2886 (m : Model) : m.v 19 = m.v 93 → m.v 101 ≤ m.v 20 → False := by
  intro e alt
  rw [perm302 m, perm315 m] at e
  rw [perm415 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2912 (m : Model) : m.v 29 = m.v 83 → m.outer 85 → m.v 37 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm405 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2915 (m : Model) : m.v 29 = m.v 83 → ¬ m.outer 85 → m.v 86 ≤ m.v 46 → False := by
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

theorem c2917 (m : Model) : m.v 29 = m.v 83 → ¬ m.outer 85 → m.v 87 ≤ m.v 47 → False := by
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

theorem c2950 (m : Model) : m.v 11 = m.v 158 → m.v 166 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm326 m] at e
  rw [perm426 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2951 (m : Model) : m.v 11 = m.v 158 → m.v 174 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm326 m] at e
  rw [perm526 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c2976 (m : Model) : m.v 19 = m.v 94 → m.v 102 ≤ m.v 20 → False := by
  intro e alt
  rw [perm302 m, perm316 m] at e
  rw [perm416 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2977 (m : Model) : m.v 19 = m.v 94 → m.v 110 ≤ m.v 21 → False := by
  intro e alt
  rw [perm302 m, perm316 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c2982 (m : Model) : m.v 20 = m.v 102 → m.v 110 ≤ m.v 21 → False := by
  intro e alt
  rw [perm402 m, perm416 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c3002 (m : Model) : m.v 30 = m.v 83 → m.outer 86 → m.v 38 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm306 m, perm312 m] at e
  rw [perm406 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3005 (m : Model) : m.v 30 = m.v 83 → ¬ m.outer 86 → m.v 85 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm306 m, perm312 m] at e
  rw [perm512 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3041 (m : Model) : m.v 11 = m.v 159 → m.v 175 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm327 m] at e
  rw [perm527 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c3042 (m : Model) : m.v 11 = m.v 159 → m.v 183 ≤ m.v 14 → False := by
  intro e alt
  rw [perm301 m, perm327 m] at e
  rw [perm627 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c3046 (m : Model) : m.v 12 = m.v 167 → m.v 175 ≤ m.v 13 → False := by
  intro e alt
  rw [perm401 m, perm427 m] at e
  rw [perm527 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c3066 (m : Model) : m.v 19 = m.v 95 → m.v 103 ≤ m.v 20 → False := by
  intro e alt
  rw [perm302 m, perm317 m] at e
  rw [perm417 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c3067 (m : Model) : m.v 19 = m.v 95 → m.v 111 ≤ m.v 21 → False := by
  intro e alt
  rw [perm302 m, perm317 m] at e
  rw [perm517 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c3068 (m : Model) : m.v 19 = m.v 95 → m.v 119 ≤ m.v 22 → False := by
  intro e alt
  rw [perm302 m, perm317 m] at e
  rw [perm617 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c3072 (m : Model) : m.v 20 = m.v 103 → m.v 111 ≤ m.v 21 → False := by
  intro e alt
  rw [perm402 m, perm417 m] at e
  rw [perm517 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c3142 (m : Model) : m.v 14 = m.v 230 → m.v 231 ≤ m.v 15 → False := by
  intro e alt
  rw [perm601 m, perm634 m] at e
  rw [perm734 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c3168 (m : Model) : m.v 30 = m.v 102 → m.v 103 ≤ m.v 31 → False := by
  intro e alt
  rw [perm603 m, perm614 m] at e
  rw [perm714 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c3179 (m : Model) : m.v 30 = m.v 102 → m.v 31 = m.v 103 → False := by
  intro e e₂
  rw [perm603 m, perm614 m] at e
  rw [perm703 m, perm714 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3183 (m : Model) : m.v 20 = m.v 83 → ¬ m.outer 92 → m.v 93 ≤ m.v 37 → False := by
  intro e p alt
  rw [perm204 m, perm213 m] at e
  rw [perm513 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3186 (m : Model) : m.v 20 = m.v 83 → m.outer 92 → m.v 39 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm204 m, perm213 m] at e
  rw [perm704 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3190 (m : Model) : m.v 37 = m.v 93 → m.outer 92 → m.v 83 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm504 m, perm513 m] at e
  rw [perm213 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3193 (m : Model) : m.v 37 = m.v 93 → ¬ m.outer 92 → m.v 94 ≤ m.v 38 → False := by
  intro e p alt
  rw [perm504 m, perm513 m] at e
  rw [perm613 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3212 (m : Model) : m.v 20 = m.v 83 → m.v 37 = m.v 93 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm504 m, perm513 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3213 (m : Model) : m.v 20 = m.v 83 → m.v 38 = m.v 94 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm604 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3214 (m : Model) : m.v 20 = m.v 83 → m.v 39 = m.v 95 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm704 m, perm713 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3220 (m : Model) : m.v 10 = m.v 157 → m.v 229 ≤ m.v 12 → False := by
  intro e alt
  rw [perm201 m, perm235 m] at e
  rw [perm435 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c3246 (m : Model) : m.v 19 = m.v 85 → m.v 101 ≤ m.v 28 → False := by
  intro e alt
  rw [perm203 m, perm215 m] at e
  rw [perm415 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c3258 (m : Model) : m.v 30 = m.v 110 → m.v 111 ≤ m.v 31 → False := by
  intro e alt
  rw [perm603 m, perm615 m] at e
  rw [perm715 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c3272 (m : Model) : m.v 21 = m.v 83 → m.outer 93 → m.v 37 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm405 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3273 (m : Model) : m.v 21 = m.v 83 → ¬ m.outer 93 → m.v 92 ≤ m.v 37 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm413 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3275 (m : Model) : m.v 21 = m.v 83 → ¬ m.outer 93 → m.v 94 ≤ m.v 46 → False := by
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

theorem c3276 (m : Model) : m.v 21 = m.v 83 → m.outer 93 → m.v 47 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm205 m, perm213 m] at e
  rw [perm705 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3277 (m : Model) : m.v 21 = m.v 83 → ¬ m.outer 93 → m.v 95 ≤ m.v 47 → False := by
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

theorem c3280 (m : Model) : m.v 37 = m.v 92 → m.outer 93 → m.v 83 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm213 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c3281 (m : Model) : m.v 37 = m.v 92 → ¬ m.outer 93 → m.v 21 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm205 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3284 (m : Model) : m.v 37 = m.v 92 → m.outer 93 → m.v 47 ≤ m.v 95 → False := by
  intro e p alt
  rw [perm405 m, perm413 m] at e
  rw [perm705 m, perm713 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3285 (m : Model) : m.v 37 = m.v 92 → ¬ m.outer 93 → m.v 95 ≤ m.v 47 → False := by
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

theorem c3302 (m : Model) : m.v 21 = m.v 83 → m.v 37 = m.v 92 → False := by
  intro e e₂
  rw [perm205 m, perm213 m] at e
  rw [perm405 m, perm413 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c3310 (m : Model) : m.v 10 = m.v 158 → m.v 230 ≤ m.v 12 → False := by
  intro e alt
  rw [perm201 m, perm236 m] at e
  rw [perm436 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c3311 (m : Model) : m.v 10 = m.v 158 → m.v 238 ≤ m.v 13 → False := by
  intro e alt
  rw [perm201 m, perm236 m] at e
  rw [perm536 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c3336 (m : Model) : m.v 19 = m.v 86 → m.v 102 ≤ m.v 28 → False := by
  intro e alt
  rw [perm203 m, perm216 m] at e
  rw [perm416 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c3342 (m : Model) : m.v 28 = m.v 102 → m.v 110 ≤ m.v 29 → False := by
  intro e alt
  rw [perm403 m, perm416 m] at e
  rw [perm516 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c3362 (m : Model) : m.v 22 = m.v 83 → m.outer 94 → m.v 38 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm206 m, perm213 m] at e
  rw [perm406 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c3367 (m : Model) : m.v 22 = m.v 83 → ¬ m.outer 94 → m.v 95 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm206 m, perm213 m] at e
  rw [perm713 m, perm706 m] at alt
  apply strict_cross (m.hp 7) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c3400 (m : Model) : m.v 10 = m.v 159 → m.v 231 ≤ m.v 12 → False := by
  intro e alt
  rw [perm201 m, perm237 m] at e
  rw [perm437 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c3426 (m : Model) : m.v 19 = m.v 87 → m.v 103 ≤ m.v 28 → False := by
  intro e alt
  rw [perm203 m, perm217 m] at e
  rw [perm417 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c3528 (m : Model) : m.v 38 = m.v 110 → m.v 111 ≤ m.v 39 → False := by
  intro e alt
  rw [perm604 m, perm615 m] at e
  rw [perm715 m, perm704 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c3542 (m : Model) : m.v 21 = m.v 84 → m.outer 101 → m.v 29 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm205 m, perm214 m] at e
  rw [perm305 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt


end RectangularCircumradii.Signed.GPEight
