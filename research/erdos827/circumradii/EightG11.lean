import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c954 (m : Model) : m.hi 1847 → m.v 231 ≤ m.v 230 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm347 m, perm346 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c955 (m : Model) : ¬ m.hi 1847 → m.v 230 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm346 m, perm347 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 3 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c956 (m : Model) : m.hi 1911 → ¬ m.hi 2423 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c957 (m : Model) : m.hi 1911 → m.v 375 ≤ m.v 247 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm675 m, perm673 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c959 (m : Model) : m.hi 1911 → m.v 375 ≤ m.v 239 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm576 m, perm573 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c963 (m : Model) : m.hi 1911 → m.v 247 ≤ m.v 239 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm376 m, perm375 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c965 (m : Model) : m.hi 1911 → m.v 247 ≤ m.v 238 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm367 m, perm365 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c967 (m : Model) : m.hi 1911 → m.v 239 ≤ m.v 238 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm357 m, perm356 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c968 (m : Model) : ¬ m.hi 1911 → m.v 238 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm356 m, perm357 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 3 5 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c969 (m : Model) : m.hi 2423 → m.v 375 ≤ m.v 311 → False := by
  intro h alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm675 m, perm674 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c971 (m : Model) : m.hi 2423 → m.v 375 ≤ m.v 303 → False := by
  intro h alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm576 m, perm574 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c975 (m : Model) : m.hi 2423 → m.v 311 ≤ m.v 303 → False := by
  intro h alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm476 m, perm475 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c976 (m : Model) : ¬ m.hi 2423 → m.v 303 ≤ m.v 311 → False := by
  intro h alt
  change ¬ 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm475 m, perm476 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 4 7 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c979 (m : Model) : m.hi 2423 → m.v 303 ≤ m.v 302 → False := by
  intro h alt
  change 1 < m.x 4 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm457 m, perm456 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c983 (m : Model) : m.v 12 = m.v 156 → m.v 157 ≤ m.v 13 → False := by
  intro e alt
  rw [perm401 m, perm423 m] at e
  rw [perm523 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c984 (m : Model) : m.v 12 = m.v 156 → m.v 158 ≤ m.v 14 → False := by
  intro e alt
  rw [perm401 m, perm423 m] at e
  rw [perm623 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c985 (m : Model) : m.v 12 = m.v 156 → m.v 159 ≤ m.v 15 → False := by
  intro e alt
  rw [perm401 m, perm423 m] at e
  rw [perm723 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c989 (m : Model) : m.v 13 = m.v 157 → m.v 158 ≤ m.v 14 → False := by
  intro e alt
  rw [perm501 m, perm523 m] at e
  rw [perm623 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c990 (m : Model) : m.v 13 = m.v 157 → m.v 159 ≤ m.v 15 → False := by
  intro e alt
  rw [perm501 m, perm523 m] at e
  rw [perm723 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c995 (m : Model) : m.v 14 = m.v 158 → m.v 159 ≤ m.v 15 → False := by
  intro e alt
  rw [perm601 m, perm623 m] at e
  rw [perm723 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1010 (m : Model) : m.v 20 = m.v 92 → m.v 94 ≤ m.v 22 → False := by
  intro e alt
  rw [perm402 m, perm413 m] at e
  rw [perm613 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1011 (m : Model) : m.v 20 = m.v 92 → m.v 95 ≤ m.v 23 → False := by
  intro e alt
  rw [perm402 m, perm413 m] at e
  rw [perm713 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1015 (m : Model) : m.v 21 = m.v 93 → m.v 94 ≤ m.v 22 → False := by
  intro e alt
  rw [perm502 m, perm513 m] at e
  rw [perm613 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1016 (m : Model) : m.v 21 = m.v 93 → m.v 95 ≤ m.v 23 → False := by
  intro e alt
  rw [perm502 m, perm513 m] at e
  rw [perm713 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1021 (m : Model) : m.v 22 = m.v 94 → m.v 95 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm613 m] at e
  rw [perm713 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1043 (m : Model) : m.v 29 = m.v 85 → m.outer 83 → m.v 84 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1044 (m : Model) : m.v 29 = m.v 85 → ¬ m.outer 83 → m.v 28 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1059 (m : Model) : m.v 31 = m.v 87 → m.outer 83 → m.v 84 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1060 (m : Model) : m.v 31 = m.v 87 → ¬ m.outer 83 → m.v 28 ≤ m.v 84 → False := by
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

theorem c1061 (m : Model) : m.v 31 = m.v 87 → m.outer 83 → m.v 85 ≤ m.v 29 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm512 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1062 (m : Model) : m.v 31 = m.v 87 → ¬ m.outer 83 → m.v 29 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm503 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1063 (m : Model) : m.v 31 = m.v 87 → m.outer 83 → m.v 86 ≤ m.v 30 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm612 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1064 (m : Model) : m.v 31 = m.v 87 → ¬ m.outer 83 → m.v 30 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm703 m, perm712 m] at e
  rw [perm603 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1065 (m : Model) : m.v 28 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm503 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1066 (m : Model) : m.v 28 = m.v 84 → m.v 30 = m.v 86 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm603 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1067 (m : Model) : m.v 28 = m.v 84 → m.v 31 = m.v 87 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 8) ≠ 7) (one_anchor (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1069 (m : Model) : m.v 29 = m.v 85 → m.v 31 = m.v 87 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1070 (m : Model) : m.v 30 = m.v 86 → m.v 31 = m.v 87 → False := by
  intro e e₂
  rw [perm603 m, perm612 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1073 (m : Model) : m.v 11 = m.v 156 → m.v 165 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm324 m] at e
  rw [perm524 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1074 (m : Model) : m.v 11 = m.v 156 → m.v 166 ≤ m.v 14 → False := by
  intro e alt
  rw [perm301 m, perm324 m] at e
  rw [perm624 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1079 (m : Model) : m.v 13 = m.v 165 → m.v 166 ≤ m.v 14 → False := by
  intro e alt
  rw [perm501 m, perm524 m] at e
  rw [perm624 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1080 (m : Model) : m.v 13 = m.v 165 → m.v 167 ≤ m.v 15 → False := by
  intro e alt
  rw [perm501 m, perm524 m] at e
  rw [perm724 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1099 (m : Model) : m.v 19 = m.v 92 → m.v 101 ≤ m.v 21 → False := by
  intro e alt
  rw [perm302 m, perm314 m] at e
  rw [perm514 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1100 (m : Model) : m.v 19 = m.v 92 → m.v 102 ≤ m.v 22 → False := by
  intro e alt
  rw [perm302 m, perm314 m] at e
  rw [perm614 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1105 (m : Model) : m.v 21 = m.v 101 → m.v 102 ≤ m.v 22 → False := by
  intro e alt
  rw [perm502 m, perm514 m] at e
  rw [perm614 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1106 (m : Model) : m.v 21 = m.v 101 → m.v 103 ≤ m.v 23 → False := by
  intro e alt
  rw [perm502 m, perm514 m] at e
  rw [perm714 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1111 (m : Model) : m.v 22 = m.v 102 → m.v 103 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm614 m] at e
  rw [perm714 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1134 (m : Model) : m.v 37 = m.v 85 → ¬ m.outer 84 → m.v 28 ≤ m.v 83 → False := by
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

theorem c1135 (m : Model) : m.v 37 = m.v 85 → m.outer 84 → m.v 38 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm604 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1137 (m : Model) : m.v 37 = m.v 85 → m.outer 84 → m.v 39 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm704 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1144 (m : Model) : m.v 38 = m.v 86 → ¬ m.outer 84 → m.v 37 ≤ m.v 85 → False := by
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

theorem c1145 (m : Model) : m.v 38 = m.v 86 → m.outer 84 → m.v 39 ≤ m.v 87 → False := by
  intro e p alt
  rw [perm604 m, perm612 m] at e
  rw [perm704 m, perm712 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1149 (m : Model) : m.v 39 = m.v 87 → m.outer 84 → m.v 83 ≤ m.v 28 → False := by
  intro e p alt
  rw [perm704 m, perm712 m] at e
  rw [perm312 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1152 (m : Model) : m.v 39 = m.v 87 → ¬ m.outer 84 → m.v 37 ≤ m.v 85 → False := by
  intro e p alt
  rw [perm704 m, perm712 m] at e
  rw [perm504 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1154 (m : Model) : m.v 39 = m.v 87 → ¬ m.outer 84 → m.v 38 ≤ m.v 86 → False := by
  intro e p alt
  rw [perm704 m, perm712 m] at e
  rw [perm604 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1155 (m : Model) : m.v 28 = m.v 83 → m.v 37 = m.v 85 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm504 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1156 (m : Model) : m.v 28 = m.v 83 → m.v 38 = m.v 86 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm604 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1157 (m : Model) : m.v 28 = m.v 83 → m.v 39 = m.v 87 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm704 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 7) (one_anchor (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1159 (m : Model) : m.v 37 = m.v 85 → m.v 39 = m.v 87 → False := by
  intro e e₂
  rw [perm504 m, perm512 m] at e
  rw [perm704 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1160 (m : Model) : m.v 38 = m.v 86 → m.v 39 = m.v 87 → False := by
  intro e e₂
  rw [perm604 m, perm612 m] at e
  rw [perm704 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 8) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1163 (m : Model) : m.v 11 = m.v 157 → m.v 165 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm325 m] at e
  rw [perm425 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1164 (m : Model) : m.v 11 = m.v 157 → m.v 174 ≤ m.v 14 → False := by
  intro e alt
  rw [perm301 m, perm325 m] at e
  rw [perm625 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1169 (m : Model) : m.v 12 = m.v 165 → m.v 174 ≤ m.v 14 → False := by
  intro e alt
  rw [perm401 m, perm425 m] at e
  rw [perm625 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1170 (m : Model) : m.v 12 = m.v 165 → m.v 175 ≤ m.v 15 → False := by
  intro e alt
  rw [perm401 m, perm425 m] at e
  rw [perm725 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c1189 (m : Model) : m.v 19 = m.v 93 → m.v 101 ≤ m.v 20 → False := by
  intro e alt
  rw [perm302 m, perm315 m] at e
  rw [perm415 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1190 (m : Model) : m.v 19 = m.v 93 → m.v 110 ≤ m.v 22 → False := by
  intro e alt
  rw [perm302 m, perm315 m] at e
  rw [perm615 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1195 (m : Model) : m.v 20 = m.v 101 → m.v 110 ≤ m.v 22 → False := by
  intro e alt
  rw [perm402 m, perm415 m] at e
  rw [perm615 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1196 (m : Model) : m.v 20 = m.v 101 → m.v 111 ≤ m.v 23 → False := by
  intro e alt
  rw [perm402 m, perm415 m] at e
  rw [perm715 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1201 (m : Model) : m.v 22 = m.v 110 → m.v 111 ≤ m.v 23 → False := by
  intro e alt
  rw [perm602 m, perm615 m] at e
  rw [perm715 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c1215 (m : Model) : m.v 29 = m.v 83 → m.outer 85 → m.v 37 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm305 m, perm312 m] at e
  rw [perm405 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt


end RectangularCircumradii.Signed.Eight
