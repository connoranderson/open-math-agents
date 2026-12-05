import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1675 (m : Model) : m.v 74 = m.v 124 → m.v 11 ≤ m.v 19 → False := by
  intro e alt
  rw [perm314 m, perm325 m] at e
  rw [perm014 m, perm025 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1676 (m : Model) : m.v 74 = m.v 124 → m.v 139 ≤ m.v 83 → False := by
  intro e alt
  rw [perm314 m, perm325 m] at e
  rw [perm625 m, perm614 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1677 (m : Model) : m.v 83 = m.v 139 → ¬ m.v 83 ≤ m.v 139 → False := neg_eq_left

theorem c1678 (m : Model) : m.v 83 = m.v 139 → ¬ m.v 139 ≤ m.v 83 → False := neg_eq_right

theorem c1681 (m : Model) : m.v 11 = m.v 19 → m.v 74 = m.v 124 → False := by
  intro e e₂
  rw [perm014 m, perm025 m] at e
  rw [perm314 m, perm325 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1683 (m : Model) : m.v 74 = m.v 124 → m.v 83 = m.v 139 → False := by
  intro e e₂
  rw [perm314 m, perm325 m] at e
  rw [perm614 m, perm625 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1684 (m : Model) : m.v 12 = m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_eq_left

theorem c1685 (m : Model) : m.v 12 = m.v 18 → ¬ m.v 18 ≤ m.v 12 → False := neg_eq_right

theorem c1686 (m : Model) : m.v 12 = m.v 18 → m.outer 474 → m.v 75 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1687 (m : Model) : m.v 12 = m.v 18 → ¬ m.outer 474 → m.v 123 ≤ m.v 75 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm324 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1688 (m : Model) : m.v 12 = m.v 18 → m.outer 474 → m.v 90 ≤ m.v 132 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm615 m, perm624 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1689 (m : Model) : m.v 12 = m.v 18 → ¬ m.outer 474 → m.v 132 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm015 m, perm024 m] at e
  rw [perm624 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1690 (m : Model) : m.v 75 = m.v 123 → ¬ m.v 75 ≤ m.v 123 → False := neg_eq_left

theorem c1691 (m : Model) : m.v 75 = m.v 123 → ¬ m.v 123 ≤ m.v 75 → False := neg_eq_right

theorem c1692 (m : Model) : m.v 75 = m.v 123 → m.outer 474 → m.v 18 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm315 m, perm324 m] at e
  rw [perm024 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1695 (m : Model) : m.v 75 = m.v 123 → ¬ m.outer 474 → m.v 132 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm315 m, perm324 m] at e
  rw [perm624 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1696 (m : Model) : m.v 90 = m.v 132 → ¬ m.v 90 ≤ m.v 132 → False := neg_eq_left

theorem c1697 (m : Model) : m.v 90 = m.v 132 → ¬ m.v 132 ≤ m.v 90 → False := neg_eq_right

theorem c1698 (m : Model) : m.v 90 = m.v 132 → m.outer 474 → m.v 18 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm615 m, perm624 m] at e
  rw [perm024 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1699 (m : Model) : m.v 90 = m.v 132 → ¬ m.outer 474 → m.v 12 ≤ m.v 18 → False := by
  intro e p alt
  rw [perm615 m, perm624 m] at e
  rw [perm015 m, perm024 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1700 (m : Model) : m.v 90 = m.v 132 → m.outer 474 → m.v 123 ≤ m.v 75 → False := by
  intro e p alt
  rw [perm615 m, perm624 m] at e
  rw [perm324 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1701 (m : Model) : m.v 90 = m.v 132 → ¬ m.outer 474 → m.v 75 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm615 m, perm624 m] at e
  rw [perm315 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1702 (m : Model) : m.v 12 = m.v 18 → m.v 75 = m.v 123 → False := by
  intro e e₂
  rw [perm015 m, perm024 m] at e
  rw [perm315 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1703 (m : Model) : m.v 12 = m.v 18 → m.v 90 = m.v 132 → False := by
  intro e e₂
  rw [perm015 m, perm024 m] at e
  rw [perm615 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1705 (m : Model) : m.v 9 = m.v 34 → ¬ m.v 9 ≤ m.v 34 → False := neg_eq_left

theorem c1706 (m : Model) : m.v 9 = m.v 34 → ¬ m.v 34 ≤ m.v 9 → False := neg_eq_right

theorem c1709 (m : Model) : m.v 66 = m.v 181 → ¬ m.v 66 ≤ m.v 181 → False := neg_eq_left

theorem c1710 (m : Model) : m.v 66 = m.v 181 → ¬ m.v 181 ≤ m.v 66 → False := neg_eq_right

theorem c1714 (m : Model) : m.v 68 = m.v 237 → ¬ m.v 237 ≤ m.v 68 → False := neg_eq_right

theorem c1716 (m : Model) : m.v 68 = m.v 237 → m.v 66 ≤ m.v 181 → False := by
  intro e alt
  rw [perm512 m, perm546 m] at e
  rw [perm312 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1720 (m : Model) : m.v 11 = m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_eq_left

theorem c1721 (m : Model) : m.v 11 = m.v 20 → ¬ m.v 20 ≤ m.v 11 → False := neg_eq_right

theorem c1724 (m : Model) : m.v 74 = m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_eq_left

theorem c1725 (m : Model) : m.v 74 = m.v 125 → ¬ m.v 125 ≤ m.v 74 → False := neg_eq_right

theorem c1726 (m : Model) : m.v 74 = m.v 125 → m.v 11 ≤ m.v 20 → False := by
  intro e alt
  rw [perm314 m, perm326 m] at e
  rw [perm014 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1729 (m : Model) : m.v 82 = m.v 139 → ¬ m.v 139 ≤ m.v 82 → False := neg_eq_right

theorem c1731 (m : Model) : m.v 82 = m.v 139 → m.v 74 ≤ m.v 125 → False := by
  intro e alt
  rw [perm514 m, perm526 m] at e
  rw [perm314 m, perm326 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1732 (m : Model) : m.v 11 = m.v 20 → m.v 74 = m.v 125 → False := by
  intro e e₂
  rw [perm014 m, perm026 m] at e
  rw [perm314 m, perm326 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1735 (m : Model) : m.v 13 = m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_eq_left

theorem c1736 (m : Model) : m.v 13 = m.v 18 → ¬ m.v 18 ≤ m.v 13 → False := neg_eq_right

theorem c1737 (m : Model) : m.v 13 = m.v 18 → m.outer 475 → m.v 76 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm016 m, perm024 m] at e
  rw [perm316 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1740 (m : Model) : m.v 13 = m.v 18 → ¬ m.outer 475 → m.v 131 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm016 m, perm024 m] at e
  rw [perm524 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1741 (m : Model) : m.v 76 = m.v 123 → ¬ m.v 76 ≤ m.v 123 → False := neg_eq_left

theorem c1742 (m : Model) : m.v 76 = m.v 123 → ¬ m.v 123 ≤ m.v 76 → False := neg_eq_right

theorem c1743 (m : Model) : m.v 76 = m.v 123 → m.outer 475 → m.v 18 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm316 m, perm324 m] at e
  rw [perm024 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1746 (m : Model) : m.v 76 = m.v 123 → ¬ m.outer 475 → m.v 131 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm316 m, perm324 m] at e
  rw [perm524 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1747 (m : Model) : m.v 90 = m.v 131 → ¬ m.v 90 ≤ m.v 131 → False := neg_eq_left

theorem c1748 (m : Model) : m.v 90 = m.v 131 → ¬ m.v 131 ≤ m.v 90 → False := neg_eq_right

theorem c1753 (m : Model) : m.v 13 = m.v 18 → m.v 76 = m.v 123 → False := by
  intro e e₂
  rw [perm016 m, perm024 m] at e
  rw [perm316 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1755 (m : Model) : m.v 76 = m.v 123 → m.v 90 = m.v 131 → False := by
  intro e e₂
  rw [perm316 m, perm324 m] at e
  rw [perm516 m, perm524 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1756 (m : Model) : m.v 9 = m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_eq_left

theorem c1757 (m : Model) : m.v 9 = m.v 41 → ¬ m.v 41 ≤ m.v 9 → False := neg_eq_right

theorem c1760 (m : Model) : m.v 66 = m.v 188 → ¬ m.v 66 ≤ m.v 188 → False := neg_eq_left

theorem c1761 (m : Model) : m.v 66 = m.v 188 → ¬ m.v 188 ≤ m.v 66 → False := neg_eq_right

theorem c1762 (m : Model) : m.v 66 = m.v 188 → m.v 9 ≤ m.v 41 → False := by
  intro e alt
  rw [perm312 m, perm356 m] at e
  rw [perm012 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c1765 (m : Model) : m.v 67 = m.v 237 → ¬ m.v 237 ≤ m.v 67 → False := neg_eq_right

theorem c1767 (m : Model) : m.v 67 = m.v 237 → m.v 66 ≤ m.v 188 → False := by
  intro e alt
  rw [perm412 m, perm456 m] at e
  rw [perm312 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c1771 (m : Model) : m.v 12 = m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_eq_left

theorem c1772 (m : Model) : m.v 12 = m.v 20 → ¬ m.v 20 ≤ m.v 12 → False := neg_eq_right

theorem c1773 (m : Model) : m.v 12 = m.v 20 → m.v 125 ≤ m.v 75 → False := by
  intro e alt
  rw [perm015 m, perm026 m] at e
  rw [perm326 m, perm315 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1774 (m : Model) : m.v 12 = m.v 20 → m.v 132 ≤ m.v 82 → False := by
  intro e alt
  rw [perm015 m, perm026 m] at e
  rw [perm426 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1775 (m : Model) : m.v 75 = m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_eq_left

theorem c1776 (m : Model) : m.v 75 = m.v 125 → ¬ m.v 125 ≤ m.v 75 → False := neg_eq_right

theorem c1777 (m : Model) : m.v 75 = m.v 125 → m.v 12 ≤ m.v 20 → False := by
  intro e alt
  rw [perm315 m, perm326 m] at e
  rw [perm015 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1778 (m : Model) : m.v 75 = m.v 125 → m.v 132 ≤ m.v 82 → False := by
  intro e alt
  rw [perm315 m, perm326 m] at e
  rw [perm426 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1779 (m : Model) : m.v 82 = m.v 132 → ¬ m.v 82 ≤ m.v 132 → False := neg_eq_left

theorem c1780 (m : Model) : m.v 82 = m.v 132 → ¬ m.v 132 ≤ m.v 82 → False := neg_eq_right

theorem c1781 (m : Model) : m.v 82 = m.v 132 → m.v 12 ≤ m.v 20 → False := by
  intro e alt
  rw [perm415 m, perm426 m] at e
  rw [perm015 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1782 (m : Model) : m.v 82 = m.v 132 → m.v 75 ≤ m.v 125 → False := by
  intro e alt
  rw [perm415 m, perm426 m] at e
  rw [perm315 m, perm326 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1783 (m : Model) : m.v 12 = m.v 20 → m.v 75 = m.v 125 → False := by
  intro e e₂
  rw [perm015 m, perm026 m] at e
  rw [perm315 m, perm326 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1784 (m : Model) : m.v 12 = m.v 20 → m.v 82 = m.v 132 → False := by
  intro e e₂
  rw [perm015 m, perm026 m] at e
  rw [perm415 m, perm426 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1785 (m : Model) : m.v 75 = m.v 125 → m.v 82 = m.v 132 → False := by
  intro e e₂
  rw [perm315 m, perm326 m] at e
  rw [perm415 m, perm426 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1786 (m : Model) : m.v 13 = m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_eq_left

theorem c1787 (m : Model) : m.v 13 = m.v 19 → ¬ m.v 19 ≤ m.v 13 → False := neg_eq_right

theorem c1792 (m : Model) : m.v 76 = m.v 124 → ¬ m.v 76 ≤ m.v 124 → False := neg_eq_left

theorem c1793 (m : Model) : m.v 76 = m.v 124 → ¬ m.v 124 ≤ m.v 76 → False := neg_eq_right

theorem c1794 (m : Model) : m.v 76 = m.v 124 → m.outer 482 → m.v 19 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm316 m, perm325 m] at e
  rw [perm025 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1797 (m : Model) : m.v 76 = m.v 124 → ¬ m.outer 482 → m.v 131 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm316 m, perm325 m] at e
  rw [perm425 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1798 (m : Model) : m.v 83 = m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_eq_left

theorem c1799 (m : Model) : m.v 83 = m.v 131 → ¬ m.v 131 ≤ m.v 83 → False := neg_eq_right

theorem c1804 (m : Model) : m.v 13 = m.v 19 → m.v 76 = m.v 124 → False := by
  intro e e₂
  rw [perm016 m, perm025 m] at e
  rw [perm316 m, perm325 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1807 (m : Model) : m.v 10 = m.v 33 → ¬ m.v 10 ≤ m.v 33 → False := neg_eq_left

theorem c1808 (m : Model) : m.v 10 = m.v 33 → ¬ m.v 33 ≤ m.v 10 → False := neg_eq_right

theorem c1809 (m : Model) : m.v 10 = m.v 33 → m.v 131 ≤ m.v 66 → False := by
  intro e alt
  rw [perm013 m, perm045 m] at e
  rw [perm245 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1811 (m : Model) : m.v 66 = m.v 131 → ¬ m.v 66 ≤ m.v 131 → False := neg_eq_left

theorem c1812 (m : Model) : m.v 66 = m.v 131 → ¬ m.v 131 ≤ m.v 66 → False := neg_eq_right

theorem c1815 (m : Model) : m.v 76 = m.v 237 → ¬ m.v 76 ≤ m.v 237 → False := neg_eq_left

theorem c1816 (m : Model) : m.v 76 = m.v 237 → ¬ m.v 237 ≤ m.v 76 → False := neg_eq_right

theorem c1822 (m : Model) : m.v 11 = m.v 26 → ¬ m.v 11 ≤ m.v 26 → False := neg_eq_left

theorem c1823 (m : Model) : m.v 11 = m.v 26 → ¬ m.v 26 ≤ m.v 11 → False := neg_eq_right

theorem c1824 (m : Model) : m.v 11 = m.v 26 → m.v 124 ≤ m.v 67 → False := by
  intro e alt
  rw [perm014 m, perm035 m] at e
  rw [perm235 m, perm214 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1826 (m : Model) : m.v 67 = m.v 124 → ¬ m.v 67 ≤ m.v 124 → False := neg_eq_left

theorem c1827 (m : Model) : m.v 67 = m.v 124 → ¬ m.v 124 ≤ m.v 67 → False := neg_eq_right

theorem c1830 (m : Model) : m.v 83 = m.v 188 → ¬ m.v 83 ≤ m.v 188 → False := neg_eq_left

theorem c1831 (m : Model) : m.v 83 = m.v 188 → ¬ m.v 188 ≤ m.v 83 → False := neg_eq_right

theorem c1837 (m : Model) : m.v 12 = m.v 25 → ¬ m.v 12 ≤ m.v 25 → False := neg_eq_left

theorem c1839 (m : Model) : m.v 12 = m.v 25 → m.outer 523 → m.v 68 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm015 m, perm034 m] at e
  rw [perm215 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1842 (m : Model) : m.v 12 = m.v 25 → ¬ m.outer 523 → m.v 181 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm015 m, perm034 m] at e
  rw [perm634 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1843 (m : Model) : m.v 68 = m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_eq_left

theorem c1844 (m : Model) : m.v 68 = m.v 123 → ¬ m.v 123 ≤ m.v 68 → False := neg_eq_right

theorem c1849 (m : Model) : m.v 90 = m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_eq_left

theorem c1850 (m : Model) : m.v 90 = m.v 181 → ¬ m.v 181 ≤ m.v 90 → False := neg_eq_right

theorem c1851 (m : Model) : m.v 90 = m.v 181 → m.outer 523 → m.v 25 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm615 m, perm634 m] at e
  rw [perm034 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1854 (m : Model) : m.v 90 = m.v 181 → ¬ m.outer 523 → m.v 68 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm615 m, perm634 m] at e
  rw [perm215 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1856 (m : Model) : m.v 12 = m.v 25 → m.v 90 = m.v 181 → False := by
  intro e e₂
  rw [perm015 m, perm034 m] at e
  rw [perm615 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1858 (m : Model) : m.v 10 = m.v 34 → ¬ m.v 10 ≤ m.v 34 → False := neg_eq_left

theorem c1859 (m : Model) : m.v 10 = m.v 34 → ¬ m.v 34 ≤ m.v 10 → False := neg_eq_right

theorem c1860 (m : Model) : m.v 10 = m.v 34 → m.v 132 ≤ m.v 66 → False := by
  intro e alt
  rw [perm013 m, perm046 m] at e
  rw [perm246 m, perm213 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1862 (m : Model) : m.v 66 = m.v 132 → ¬ m.v 66 ≤ m.v 132 → False := neg_eq_left

theorem c1863 (m : Model) : m.v 66 = m.v 132 → ¬ m.v 132 ≤ m.v 66 → False := neg_eq_right

theorem c1864 (m : Model) : m.v 66 = m.v 132 → m.v 10 ≤ m.v 34 → False := by
  intro e alt
  rw [perm213 m, perm246 m] at e
  rw [perm013 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1866 (m : Model) : m.v 75 = m.v 237 → ¬ m.v 75 ≤ m.v 237 → False := neg_eq_left

theorem c1867 (m : Model) : m.v 75 = m.v 237 → ¬ m.v 237 ≤ m.v 75 → False := neg_eq_right

theorem c1870 (m : Model) : m.v 10 = m.v 34 → m.v 66 = m.v 132 → False := by
  intro e e₂
  rw [perm013 m, perm046 m] at e
  rw [perm213 m, perm246 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1873 (m : Model) : m.v 11 = m.v 27 → ¬ m.v 11 ≤ m.v 27 → False := neg_eq_left

theorem c1874 (m : Model) : m.v 11 = m.v 27 → ¬ m.v 27 ≤ m.v 11 → False := neg_eq_right

theorem c1875 (m : Model) : m.v 11 = m.v 27 → m.v 125 ≤ m.v 67 → False := by
  intro e alt
  rw [perm014 m, perm036 m] at e
  rw [perm236 m, perm214 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1877 (m : Model) : m.v 67 = m.v 125 → ¬ m.v 67 ≤ m.v 125 → False := neg_eq_left

theorem c1878 (m : Model) : m.v 67 = m.v 125 → ¬ m.v 125 ≤ m.v 67 → False := neg_eq_right

theorem c1879 (m : Model) : m.v 67 = m.v 125 → m.v 11 ≤ m.v 27 → False := by
  intro e alt
  rw [perm214 m, perm236 m] at e
  rw [perm014 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1881 (m : Model) : m.v 82 = m.v 188 → ¬ m.v 82 ≤ m.v 188 → False := neg_eq_left

theorem c1882 (m : Model) : m.v 82 = m.v 188 → ¬ m.v 188 ≤ m.v 82 → False := neg_eq_right

theorem c1884 (m : Model) : m.v 82 = m.v 188 → m.v 67 ≤ m.v 125 → False := by
  intro e alt
  rw [perm514 m, perm536 m] at e
  rw [perm214 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1885 (m : Model) : m.v 11 = m.v 27 → m.v 67 = m.v 125 → False := by
  intro e e₂
  rw [perm014 m, perm036 m] at e
  rw [perm214 m, perm236 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1888 (m : Model) : m.v 13 = m.v 25 → ¬ m.v 13 ≤ m.v 25 → False := neg_eq_left

theorem c1894 (m : Model) : m.v 69 = m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_eq_left

theorem c1895 (m : Model) : m.v 69 = m.v 123 → ¬ m.v 123 ≤ m.v 69 → False := neg_eq_right

theorem c1896 (m : Model) : m.v 69 = m.v 123 → m.outer 524 → m.v 25 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm216 m, perm234 m] at e
  rw [perm034 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1899 (m : Model) : m.v 69 = m.v 123 → ¬ m.outer 524 → m.v 180 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm216 m, perm234 m] at e
  rw [perm534 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1900 (m : Model) : m.v 90 = m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_eq_left

theorem c1901 (m : Model) : m.v 90 = m.v 180 → ¬ m.v 180 ≤ m.v 90 → False := neg_eq_right

theorem c1904 (m : Model) : m.v 90 = m.v 180 → m.outer 524 → m.v 123 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm516 m, perm534 m] at e
  rw [perm234 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1908 (m : Model) : m.v 69 = m.v 123 → m.v 90 = m.v 180 → False := by
  intro e e₂
  rw [perm216 m, perm234 m] at e
  rw [perm516 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1909 (m : Model) : m.v 10 = m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_eq_left

theorem c1910 (m : Model) : m.v 10 = m.v 41 → ¬ m.v 41 ≤ m.v 10 → False := neg_eq_right

theorem c1913 (m : Model) : m.v 66 = m.v 139 → ¬ m.v 66 ≤ m.v 139 → False := neg_eq_left

theorem c1914 (m : Model) : m.v 66 = m.v 139 → ¬ m.v 139 ≤ m.v 66 → False := neg_eq_right

theorem c1915 (m : Model) : m.v 66 = m.v 139 → m.v 10 ≤ m.v 41 → False := by
  intro e alt
  rw [perm213 m, perm256 m] at e
  rw [perm013 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c1917 (m : Model) : m.v 74 = m.v 237 → ¬ m.v 74 ≤ m.v 237 → False := neg_eq_left

theorem c1918 (m : Model) : m.v 74 = m.v 237 → ¬ m.v 237 ≤ m.v 74 → False := neg_eq_right

theorem c1924 (m : Model) : m.v 12 = m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_eq_left

theorem c1925 (m : Model) : m.v 12 = m.v 27 → ¬ m.v 27 ≤ m.v 12 → False := neg_eq_right

theorem c1926 (m : Model) : m.v 12 = m.v 27 → m.v 125 ≤ m.v 68 → False := by
  intro e alt
  rw [perm015 m, perm036 m] at e
  rw [perm236 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c1928 (m : Model) : m.v 68 = m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_eq_left

theorem c1929 (m : Model) : m.v 68 = m.v 125 → ¬ m.v 125 ≤ m.v 68 → False := neg_eq_right

theorem c1930 (m : Model) : m.v 68 = m.v 125 → m.v 12 ≤ m.v 27 → False := by
  intro e alt
  rw [perm215 m, perm236 m] at e
  rw [perm015 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c1931 (m : Model) : m.v 68 = m.v 125 → m.v 181 ≤ m.v 82 → False := by
  intro e alt
  rw [perm215 m, perm236 m] at e
  rw [perm436 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c1932 (m : Model) : m.v 82 = m.v 181 → ¬ m.v 82 ≤ m.v 181 → False := neg_eq_left

theorem c1933 (m : Model) : m.v 82 = m.v 181 → ¬ m.v 181 ≤ m.v 82 → False := neg_eq_right

theorem c1936 (m : Model) : m.v 12 = m.v 27 → m.v 68 = m.v 125 → False := by
  intro e e₂
  rw [perm015 m, perm036 m] at e
  rw [perm215 m, perm236 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1938 (m : Model) : m.v 68 = m.v 125 → m.v 82 = m.v 181 → False := by
  intro e e₂
  rw [perm215 m, perm236 m] at e
  rw [perm415 m, perm436 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1939 (m : Model) : m.v 13 = m.v 26 → ¬ m.v 13 ≤ m.v 26 → False := neg_eq_left

theorem c1940 (m : Model) : m.v 13 = m.v 26 → ¬ m.v 26 ≤ m.v 13 → False := neg_eq_right

theorem c1941 (m : Model) : m.v 13 = m.v 26 → m.outer 531 → m.v 69 ≤ m.v 124 → False := by
  intro e p alt
  rw [perm016 m, perm035 m] at e
  rw [perm216 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1944 (m : Model) : m.v 13 = m.v 26 → ¬ m.outer 531 → m.v 180 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm016 m, perm035 m] at e
  rw [perm435 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1945 (m : Model) : m.v 69 = m.v 124 → ¬ m.v 69 ≤ m.v 124 → False := neg_eq_left

theorem c1946 (m : Model) : m.v 69 = m.v 124 → ¬ m.v 124 ≤ m.v 69 → False := neg_eq_right

theorem c1949 (m : Model) : m.v 69 = m.v 124 → m.outer 531 → m.v 83 ≤ m.v 180 → False := by
  intro e p alt
  rw [perm216 m, perm235 m] at e
  rw [perm416 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1950 (m : Model) : m.v 69 = m.v 124 → ¬ m.outer 531 → m.v 180 ≤ m.v 83 → False := by
  intro e p alt
  rw [perm216 m, perm235 m] at e
  rw [perm435 m, perm416 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1951 (m : Model) : m.v 83 = m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_eq_left

theorem c1952 (m : Model) : m.v 83 = m.v 180 → ¬ m.v 180 ≤ m.v 83 → False := neg_eq_right

theorem c1953 (m : Model) : m.v 83 = m.v 180 → m.outer 531 → m.v 26 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm416 m, perm435 m] at e
  rw [perm035 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1954 (m : Model) : m.v 83 = m.v 180 → ¬ m.outer 531 → m.v 13 ≤ m.v 26 → False := by
  intro e p alt
  rw [perm416 m, perm435 m] at e
  rw [perm016 m, perm035 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1955 (m : Model) : m.v 83 = m.v 180 → m.outer 531 → m.v 124 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm416 m, perm435 m] at e
  rw [perm235 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1956 (m : Model) : m.v 83 = m.v 180 → ¬ m.outer 531 → m.v 69 ≤ m.v 124 → False := by
  intro e p alt
  rw [perm416 m, perm435 m] at e
  rw [perm216 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1958 (m : Model) : m.v 13 = m.v 26 → m.v 83 = m.v 180 → False := by
  intro e e₂
  rw [perm016 m, perm035 m] at e
  rw [perm416 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1959 (m : Model) : m.v 69 = m.v 124 → m.v 83 = m.v 180 → False := by
  intro e e₂
  rw [perm216 m, perm235 m] at e
  rw [perm416 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1960 (m : Model) : m.v 11 = m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_eq_left

theorem c1961 (m : Model) : m.v 11 = m.v 41 → ¬ m.v 41 ≤ m.v 11 → False := neg_eq_right

theorem c1964 (m : Model) : m.v 67 = m.v 139 → ¬ m.v 67 ≤ m.v 139 → False := neg_eq_left

theorem c1965 (m : Model) : m.v 67 = m.v 139 → ¬ m.v 139 ≤ m.v 67 → False := neg_eq_right

theorem c1968 (m : Model) : m.v 74 = m.v 188 → ¬ m.v 74 ≤ m.v 188 → False := neg_eq_left

theorem c1969 (m : Model) : m.v 74 = m.v 188 → ¬ m.v 188 ≤ m.v 74 → False := neg_eq_right

theorem c1971 (m : Model) : m.v 74 = m.v 188 → m.v 67 ≤ m.v 139 → False := by
  intro e alt
  rw [perm314 m, perm356 m] at e
  rw [perm214 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c1975 (m : Model) : m.v 12 = m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_eq_left

theorem c1976 (m : Model) : m.v 12 = m.v 34 → ¬ m.v 34 ≤ m.v 12 → False := neg_eq_right

theorem c1977 (m : Model) : m.v 12 = m.v 34 → m.v 132 ≤ m.v 68 → False := by
  intro e alt
  rw [perm015 m, perm046 m] at e
  rw [perm246 m, perm215 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1979 (m : Model) : m.v 68 = m.v 132 → ¬ m.v 68 ≤ m.v 132 → False := neg_eq_left

theorem c1980 (m : Model) : m.v 68 = m.v 132 → ¬ m.v 132 ≤ m.v 68 → False := neg_eq_right

theorem c1981 (m : Model) : m.v 68 = m.v 132 → m.v 12 ≤ m.v 34 → False := by
  intro e alt
  rw [perm215 m, perm246 m] at e
  rw [perm015 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1983 (m : Model) : m.v 75 = m.v 181 → ¬ m.v 75 ≤ m.v 181 → False := neg_eq_left

theorem c1984 (m : Model) : m.v 75 = m.v 181 → ¬ m.v 181 ≤ m.v 75 → False := neg_eq_right

theorem c1986 (m : Model) : m.v 75 = m.v 181 → m.v 68 ≤ m.v 132 → False := by
  intro e alt
  rw [perm315 m, perm346 m] at e
  rw [perm215 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1987 (m : Model) : m.v 12 = m.v 34 → m.v 68 = m.v 132 → False := by
  intro e e₂
  rw [perm015 m, perm046 m] at e
  rw [perm215 m, perm246 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1990 (m : Model) : m.v 13 = m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_eq_left

theorem c1996 (m : Model) : m.v 69 = m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_eq_left

theorem c1997 (m : Model) : m.v 69 = m.v 131 → ¬ m.v 131 ≤ m.v 69 → False := neg_eq_right

theorem c2002 (m : Model) : m.v 76 = m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_eq_left

theorem c2003 (m : Model) : m.v 76 = m.v 180 → ¬ m.v 180 ≤ m.v 76 → False := neg_eq_right

theorem c2004 (m : Model) : m.v 76 = m.v 180 → m.outer 580 → m.v 33 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm316 m, perm345 m] at e
  rw [perm045 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2007 (m : Model) : m.v 76 = m.v 180 → ¬ m.outer 580 → m.v 69 ≤ m.v 131 → False := by
  intro e p alt
  rw [perm316 m, perm345 m] at e
  rw [perm216 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2010 (m : Model) : m.v 69 = m.v 131 → m.v 76 = m.v 180 → False := by
  intro e e₂
  rw [perm216 m, perm245 m] at e
  rw [perm316 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2011 (m : Model) : m.v 17 = m.v 33 → ¬ m.v 17 ≤ m.v 33 → False := neg_eq_left

theorem c2012 (m : Model) : m.v 17 = m.v 33 → ¬ m.v 33 ≤ m.v 17 → False := neg_eq_right

theorem c2013 (m : Model) : m.v 17 = m.v 33 → m.v 82 ≤ m.v 66 → False := by
  intro e alt
  rw [perm023 m, perm045 m] at e
  rw [perm145 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2015 (m : Model) : m.v 66 = m.v 82 → ¬ m.v 66 ≤ m.v 82 → False := neg_eq_left

theorem c2016 (m : Model) : m.v 66 = m.v 82 → ¬ m.v 82 ≤ m.v 66 → False := neg_eq_right

theorem c2017 (m : Model) : m.v 66 = m.v 82 → m.v 17 ≤ m.v 33 → False := by
  intro e alt
  rw [perm123 m, perm145 m] at e
  rw [perm023 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2019 (m : Model) : m.v 125 = m.v 237 → ¬ m.v 125 ≤ m.v 237 → False := neg_eq_left

theorem c2020 (m : Model) : m.v 125 = m.v 237 → ¬ m.v 237 ≤ m.v 125 → False := neg_eq_right

theorem c2021 (m : Model) : m.v 125 = m.v 237 → m.v 17 ≤ m.v 33 → False := by
  intro e alt
  rw [perm623 m, perm645 m] at e
  rw [perm023 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2022 (m : Model) : m.v 125 = m.v 237 → m.v 66 ≤ m.v 82 → False := by
  intro e alt
  rw [perm623 m, perm645 m] at e
  rw [perm123 m, perm145 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2026 (m : Model) : m.v 18 = m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_eq_left

theorem c2027 (m : Model) : m.v 18 = m.v 26 → ¬ m.v 26 ≤ m.v 18 → False := neg_eq_right

theorem c2028 (m : Model) : m.v 18 = m.v 26 → m.v 75 ≤ m.v 67 → False := by
  intro e alt
  rw [perm024 m, perm035 m] at e
  rw [perm135 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2030 (m : Model) : m.v 67 = m.v 75 → ¬ m.v 67 ≤ m.v 75 → False := neg_eq_left

theorem c2031 (m : Model) : m.v 67 = m.v 75 → ¬ m.v 75 ≤ m.v 67 → False := neg_eq_right

theorem c2032 (m : Model) : m.v 67 = m.v 75 → m.v 18 ≤ m.v 26 → False := by
  intro e alt
  rw [perm124 m, perm135 m] at e
  rw [perm024 m, perm035 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2034 (m : Model) : m.v 132 = m.v 188 → ¬ m.v 132 ≤ m.v 188 → False := neg_eq_left

theorem c2035 (m : Model) : m.v 132 = m.v 188 → ¬ m.v 188 ≤ m.v 132 → False := neg_eq_right

theorem c2036 (m : Model) : m.v 132 = m.v 188 → m.v 18 ≤ m.v 26 → False := by
  intro e alt
  rw [perm624 m, perm635 m] at e
  rw [perm024 m, perm035 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2037 (m : Model) : m.v 132 = m.v 188 → m.v 67 ≤ m.v 75 → False := by
  intro e alt
  rw [perm624 m, perm635 m] at e
  rw [perm124 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2038 (m : Model) : m.v 18 = m.v 26 → m.v 67 = m.v 75 → False := by
  intro e e₂
  rw [perm024 m, perm035 m] at e
  rw [perm124 m, perm135 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2041 (m : Model) : m.v 19 = m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_eq_left

theorem c2042 (m : Model) : m.v 19 = m.v 25 → ¬ m.v 25 ≤ m.v 19 → False := neg_eq_right

theorem c2043 (m : Model) : m.v 19 = m.v 25 → m.outer 866 → m.v 68 ≤ m.v 74 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2046 (m : Model) : m.v 19 = m.v 25 → ¬ m.outer 866 → m.v 181 ≤ m.v 139 → False := by
  intro e p alt
  rw [perm025 m, perm034 m] at e
  rw [perm634 m, perm625 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2047 (m : Model) : m.v 68 = m.v 74 → ¬ m.v 68 ≤ m.v 74 → False := neg_eq_left

theorem c2048 (m : Model) : m.v 68 = m.v 74 → ¬ m.v 74 ≤ m.v 68 → False := neg_eq_right

theorem c2049 (m : Model) : m.v 68 = m.v 74 → m.outer 866 → m.v 25 ≤ m.v 19 → False := by
  intro e p alt
  rw [perm125 m, perm134 m] at e
  rw [perm034 m, perm025 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2052 (m : Model) : m.v 68 = m.v 74 → ¬ m.outer 866 → m.v 181 ≤ m.v 139 → False := by
  intro e p alt
  rw [perm125 m, perm134 m] at e
  rw [perm634 m, perm625 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2053 (m : Model) : m.v 139 = m.v 181 → ¬ m.v 139 ≤ m.v 181 → False := neg_eq_left

theorem c2054 (m : Model) : m.v 139 = m.v 181 → ¬ m.v 181 ≤ m.v 139 → False := neg_eq_right

theorem c2055 (m : Model) : m.v 139 = m.v 181 → m.outer 866 → m.v 25 ≤ m.v 19 → False := by
  intro e p alt
  rw [perm625 m, perm634 m] at e
  rw [perm034 m, perm025 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2056 (m : Model) : m.v 139 = m.v 181 → ¬ m.outer 866 → m.v 19 ≤ m.v 25 → False := by
  intro e p alt
  rw [perm625 m, perm634 m] at e
  rw [perm025 m, perm034 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2057 (m : Model) : m.v 139 = m.v 181 → m.outer 866 → m.v 74 ≤ m.v 68 → False := by
  intro e p alt
  rw [perm625 m, perm634 m] at e
  rw [perm134 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2059 (m : Model) : m.v 19 = m.v 25 → m.v 68 = m.v 74 → False := by
  intro e e₂
  rw [perm025 m, perm034 m] at e
  rw [perm125 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2060 (m : Model) : m.v 19 = m.v 25 → m.v 139 = m.v 181 → False := by
  intro e e₂
  rw [perm025 m, perm034 m] at e
  rw [perm625 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2061 (m : Model) : m.v 68 = m.v 74 → m.v 139 = m.v 181 → False := by
  intro e e₂
  rw [perm125 m, perm134 m] at e
  rw [perm625 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2062 (m : Model) : m.v 17 = m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_eq_left

theorem c2063 (m : Model) : m.v 17 = m.v 34 → ¬ m.v 34 ≤ m.v 17 → False := neg_eq_right

theorem c2064 (m : Model) : m.v 17 = m.v 34 → m.v 83 ≤ m.v 66 → False := by
  intro e alt
  rw [perm023 m, perm046 m] at e
  rw [perm146 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2066 (m : Model) : m.v 66 = m.v 83 → ¬ m.v 66 ≤ m.v 83 → False := neg_eq_left

theorem c2067 (m : Model) : m.v 66 = m.v 83 → ¬ m.v 83 ≤ m.v 66 → False := neg_eq_right

theorem c2068 (m : Model) : m.v 66 = m.v 83 → m.v 17 ≤ m.v 34 → False := by
  intro e alt
  rw [perm123 m, perm146 m] at e
  rw [perm023 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2070 (m : Model) : m.v 124 = m.v 237 → ¬ m.v 124 ≤ m.v 237 → False := neg_eq_left

theorem c2071 (m : Model) : m.v 124 = m.v 237 → ¬ m.v 237 ≤ m.v 124 → False := neg_eq_right

theorem c2072 (m : Model) : m.v 124 = m.v 237 → m.v 17 ≤ m.v 34 → False := by
  intro e alt
  rw [perm523 m, perm546 m] at e
  rw [perm023 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2073 (m : Model) : m.v 124 = m.v 237 → m.v 66 ≤ m.v 83 → False := by
  intro e alt
  rw [perm523 m, perm546 m] at e
  rw [perm123 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c2074 (m : Model) : m.v 17 = m.v 34 → m.v 66 = m.v 83 → False := by
  intro e e₂
  rw [perm023 m, perm046 m] at e
  rw [perm123 m, perm146 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)


end RectangularCircumradii.Signed.SevenMix
