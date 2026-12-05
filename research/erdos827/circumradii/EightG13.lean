import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1640 (m : Model) : m.v 19 = m.v 86 → m.v 110 ≤ m.v 29 → False := by
  intro e alt
  rw [perm203 m, perm216 m] at e
  rw [perm516 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c1667 (m : Model) : m.v 22 = m.v 83 → m.outer 94 → m.v 46 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm206 m, perm213 m] at e
  rw [perm506 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1670 (m : Model) : m.v 22 = m.v 83 → ¬ m.outer 94 → m.v 95 ≤ m.v 55 → False := by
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

theorem c1689 (m : Model) : m.v 55 = m.v 95 → m.outer 94 → m.v 83 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm706 m, perm713 m] at e
  rw [perm213 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1690 (m : Model) : m.v 55 = m.v 95 → ¬ m.outer 94 → m.v 22 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm706 m, perm713 m] at e
  rw [perm206 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1693 (m : Model) : m.v 55 = m.v 95 → m.outer 94 → m.v 93 ≤ m.v 46 → False := by
  intro e p alt
  rw [perm706 m, perm713 m] at e
  rw [perm513 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1694 (m : Model) : m.v 55 = m.v 95 → ¬ m.outer 94 → m.v 46 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm706 m, perm713 m] at e
  rw [perm506 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1700 (m : Model) : m.v 46 = m.v 93 → m.v 55 = m.v 95 → False := by
  intro e e₂
  rw [perm506 m, perm513 m] at e
  rw [perm706 m, perm713 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1704 (m : Model) : m.v 10 = m.v 159 → m.v 239 ≤ m.v 13 → False := by
  intro e alt
  rw [perm201 m, perm237 m] at e
  rw [perm537 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c1755 (m : Model) : m.v 23 = m.v 83 → m.outer 95 → m.v 39 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm207 m, perm213 m] at e
  rw [perm407 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1757 (m : Model) : m.v 23 = m.v 83 → m.outer 95 → m.v 47 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm207 m, perm213 m] at e
  rw [perm507 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1760 (m : Model) : m.v 23 = m.v 83 → ¬ m.outer 95 → m.v 94 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm207 m, perm213 m] at e
  rw [perm613 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1771 (m : Model) : m.v 47 = m.v 93 → m.outer 95 → m.v 83 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm507 m, perm513 m] at e
  rw [perm213 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1774 (m : Model) : m.v 47 = m.v 93 → ¬ m.outer 95 → m.v 39 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm507 m, perm513 m] at e
  rw [perm407 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1779 (m : Model) : m.v 55 = m.v 94 → m.outer 95 → m.v 83 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm607 m, perm613 m] at e
  rw [perm213 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1780 (m : Model) : m.v 55 = m.v 94 → ¬ m.outer 95 → m.v 23 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm607 m, perm613 m] at e
  rw [perm207 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1781 (m : Model) : m.v 55 = m.v 94 → m.outer 95 → m.v 92 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm607 m, perm613 m] at e
  rw [perm413 m, perm407 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1783 (m : Model) : m.v 55 = m.v 94 → m.outer 95 → m.v 93 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm607 m, perm613 m] at e
  rw [perm513 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1784 (m : Model) : m.v 55 = m.v 94 → ¬ m.outer 95 → m.v 47 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm607 m, perm613 m] at e
  rw [perm507 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1785 (m : Model) : m.v 23 = m.v 83 → m.v 39 = m.v 92 → False := by
  intro e e₂
  rw [perm207 m, perm213 m] at e
  rw [perm407 m, perm413 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1786 (m : Model) : m.v 23 = m.v 83 → m.v 47 = m.v 93 → False := by
  intro e e₂
  rw [perm207 m, perm213 m] at e
  rw [perm507 m, perm513 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1787 (m : Model) : m.v 23 = m.v 83 → m.v 55 = m.v 94 → False := by
  intro e e₂
  rw [perm207 m, perm213 m] at e
  rw [perm607 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1794 (m : Model) : m.v 10 = m.v 165 → m.v 302 ≤ m.v 14 → False := by
  intro e alt
  rw [perm201 m, perm245 m] at e
  rw [perm645 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c1799 (m : Model) : m.v 11 = m.v 229 → m.v 302 ≤ m.v 14 → False := by
  intro e alt
  rw [perm301 m, perm345 m] at e
  rw [perm645 m, perm601 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c1800 (m : Model) : m.v 11 = m.v 229 → m.v 303 ≤ m.v 15 → False := by
  intro e alt
  rw [perm301 m, perm345 m] at e
  rw [perm745 m, perm701 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c1819 (m : Model) : m.v 20 = m.v 85 → m.v 93 ≤ m.v 28 → False := by
  intro e alt
  rw [perm204 m, perm215 m] at e
  rw [perm315 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c1825 (m : Model) : m.v 28 = m.v 93 → m.v 110 ≤ m.v 38 → False := by
  intro e alt
  rw [perm304 m, perm315 m] at e
  rw [perm615 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c1840 (m : Model) : m.v 28 = m.v 93 → m.v 38 = m.v 110 → False := by
  intro e e₂
  rw [perm304 m, perm315 m] at e
  rw [perm604 m, perm615 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1853 (m : Model) : m.v 29 = m.v 92 → m.outer 101 → m.v 84 ≤ m.v 21 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm214 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1854 (m : Model) : m.v 29 = m.v 92 → ¬ m.outer 101 → m.v 21 ≤ m.v 84 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm205 m, perm214 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1857 (m : Model) : m.v 29 = m.v 92 → m.outer 101 → m.v 47 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm705 m, perm714 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1858 (m : Model) : m.v 29 = m.v 92 → ¬ m.outer 101 → m.v 103 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm714 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1875 (m : Model) : m.v 21 = m.v 84 → m.v 29 = m.v 92 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm305 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1876 (m : Model) : m.v 21 = m.v 84 → m.v 46 = m.v 102 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm605 m, perm614 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 6) (one_anchor (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1877 (m : Model) : m.v 21 = m.v 84 → m.v 47 = m.v 103 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm705 m, perm714 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 7) (one_anchor (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1889 (m : Model) : m.v 11 = m.v 230 → m.v 302 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm346 m] at e
  rw [perm546 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c1970 (m : Model) : m.v 46 = m.v 101 → m.v 55 = m.v 103 → False := by
  intro e e₂
  rw [perm506 m, perm514 m] at e
  rw [perm706 m, perm714 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 8) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1973 (m : Model) : m.v 10 = m.v 167 → m.v 231 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm247 m] at e
  rw [perm347 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c2025 (m : Model) : m.v 23 = m.v 84 → m.outer 103 → m.v 31 ≤ m.v 92 → False := by
  intro e p alt
  rw [perm207 m, perm214 m] at e
  rw [perm307 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2030 (m : Model) : m.v 23 = m.v 84 → ¬ m.outer 103 → m.v 102 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm207 m, perm214 m] at e
  rw [perm614 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2035 (m : Model) : m.v 31 = m.v 92 → m.outer 103 → m.v 47 ≤ m.v 101 → False := by
  intro e p alt
  rw [perm307 m, perm314 m] at e
  rw [perm507 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2038 (m : Model) : m.v 31 = m.v 92 → ¬ m.outer 103 → m.v 102 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm307 m, perm314 m] at e
  rw [perm614 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2055 (m : Model) : m.v 23 = m.v 84 → m.v 31 = m.v 92 → False := by
  intro e e₂
  rw [perm207 m, perm214 m] at e
  rw [perm307 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2058 (m : Model) : m.v 31 = m.v 92 → m.v 47 = m.v 101 → False := by
  intro e e₂
  rw [perm307 m, perm314 m] at e
  rw [perm507 m, perm514 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2063 (m : Model) : m.v 10 = m.v 174 → m.v 238 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm256 m] at e
  rw [perm356 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c2069 (m : Model) : m.v 11 = m.v 238 → m.v 302 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm356 m] at e
  rw [perm456 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c2096 (m : Model) : m.v 29 = m.v 94 → m.v 119 ≤ m.v 47 → False := by
  intro e alt
  rw [perm305 m, perm316 m] at e
  rw [perm716 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c2110 (m : Model) : m.v 29 = m.v 94 → m.v 37 = m.v 102 → False := by
  intro e e₂
  rw [perm305 m, perm316 m] at e
  rw [perm405 m, perm416 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 8) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2123 (m : Model) : m.v 30 = m.v 93 → m.outer 110 → m.v 85 ≤ m.v 22 → False := by
  intro e p alt
  rw [perm306 m, perm315 m] at e
  rw [perm215 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2128 (m : Model) : m.v 30 = m.v 93 → ¬ m.outer 110 → m.v 111 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm306 m, perm315 m] at e
  rw [perm715 m, perm706 m] at alt
  apply strict_cross (m.hp 7) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2145 (m : Model) : m.v 22 = m.v 85 → m.v 30 = m.v 93 → False := by
  intro e e₂
  rw [perm206 m, perm215 m] at e
  rw [perm306 m, perm315 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2153 (m : Model) : m.v 10 = m.v 175 → m.v 239 ≤ m.v 11 → False := by
  intro e alt
  rw [perm201 m, perm257 m] at e
  rw [perm357 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c2205 (m : Model) : m.v 23 = m.v 85 → m.outer 111 → m.v 31 ≤ m.v 93 → False := by
  intro e p alt
  rw [perm207 m, perm215 m] at e
  rw [perm307 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2207 (m : Model) : m.v 23 = m.v 85 → m.outer 111 → m.v 39 ≤ m.v 101 → False := by
  intro e p alt
  rw [perm207 m, perm215 m] at e
  rw [perm407 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2210 (m : Model) : m.v 23 = m.v 85 → ¬ m.outer 111 → m.v 110 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm207 m, perm215 m] at e
  rw [perm615 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2213 (m : Model) : m.v 31 = m.v 93 → m.outer 111 → m.v 85 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm307 m, perm315 m] at e
  rw [perm215 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2216 (m : Model) : m.v 31 = m.v 93 → ¬ m.outer 111 → m.v 101 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm307 m, perm315 m] at e
  rw [perm415 m, perm407 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2218 (m : Model) : m.v 31 = m.v 93 → ¬ m.outer 111 → m.v 110 ≤ m.v 55 → False := by
  intro e p alt
  rw [perm307 m, perm315 m] at e
  rw [perm615 m, perm607 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2235 (m : Model) : m.v 23 = m.v 85 → m.v 31 = m.v 93 → False := by
  intro e e₂
  rw [perm207 m, perm215 m] at e
  rw [perm307 m, perm315 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2236 (m : Model) : m.v 23 = m.v 85 → m.v 39 = m.v 101 → False := by
  intro e e₂
  rw [perm207 m, perm215 m] at e
  rw [perm407 m, perm415 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2269 (m : Model) : m.v 22 = m.v 87 → m.v 95 ≤ m.v 30 → False := by
  intro e alt
  rw [perm206 m, perm217 m] at e
  rw [perm317 m, perm306 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 7) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 1)
  · exact alt

theorem c2303 (m : Model) : m.v 31 = m.v 94 → m.outer 119 → m.v 86 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm307 m, perm316 m] at e
  rw [perm216 m, perm207 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2308 (m : Model) : m.v 31 = m.v 94 → ¬ m.outer 119 → m.v 110 ≤ m.v 47 → False := by
  intro e p alt
  rw [perm307 m, perm316 m] at e
  rw [perm516 m, perm507 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 8) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2325 (m : Model) : m.v 23 = m.v 86 → m.v 31 = m.v 94 → False := by
  intro e e₂
  rw [perm207 m, perm216 m] at e
  rw [perm307 m, perm316 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 7) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2334 (m : Model) : m.v 10 = m.v 92 → m.v 230 ≤ m.v 22 → False := by
  intro e alt
  rw [perm102 m, perm134 m] at e
  rw [perm634 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2339 (m : Model) : m.v 21 = m.v 229 → m.v 230 ≤ m.v 22 → False := by
  intro e alt
  rw [perm502 m, perm534 m] at e
  rw [perm634 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2340 (m : Model) : m.v 21 = m.v 229 → m.v 231 ≤ m.v 23 → False := by
  intro e alt
  rw [perm502 m, perm534 m] at e
  rw [perm734 m, perm702 m] at alt
  apply strict_cross (m.hp 7) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2350 (m : Model) : m.v 23 = m.v 231 → m.v 22 ≤ m.v 230 → False := by
  intro e alt
  rw [perm702 m, perm734 m] at e
  rw [perm602 m, perm634 m] at alt
  apply strict_cross (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (6 : Fin 8) < 7))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c2360 (m : Model) : m.v 11 = m.v 84 → m.v 166 ≤ m.v 30 → False := by
  intro e alt
  rw [perm103 m, perm124 m] at e
  rw [perm624 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c2365 (m : Model) : m.v 29 = m.v 165 → m.v 166 ≤ m.v 30 → False := by
  intro e alt
  rw [perm503 m, perm524 m] at e
  rw [perm624 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 8) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt


end RectangularCircumradii.Signed.Eight
