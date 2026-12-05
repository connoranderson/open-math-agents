import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2077 (m : Model) : m.v 18 = m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_eq_left

theorem c2078 (m : Model) : m.v 18 = m.v 27 → ¬ m.v 27 ≤ m.v 18 → False := neg_eq_right

theorem c2079 (m : Model) : m.v 18 = m.v 27 → m.v 76 ≤ m.v 67 → False := by
  intro e alt
  rw [perm024 m, perm036 m] at e
  rw [perm136 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2081 (m : Model) : m.v 67 = m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_eq_left

theorem c2082 (m : Model) : m.v 67 = m.v 76 → ¬ m.v 76 ≤ m.v 67 → False := neg_eq_right

theorem c2083 (m : Model) : m.v 67 = m.v 76 → m.v 18 ≤ m.v 27 → False := by
  intro e alt
  rw [perm124 m, perm136 m] at e
  rw [perm024 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2085 (m : Model) : m.v 131 = m.v 188 → ¬ m.v 131 ≤ m.v 188 → False := neg_eq_left

theorem c2086 (m : Model) : m.v 131 = m.v 188 → ¬ m.v 188 ≤ m.v 131 → False := neg_eq_right

theorem c2087 (m : Model) : m.v 131 = m.v 188 → m.v 18 ≤ m.v 27 → False := by
  intro e alt
  rw [perm524 m, perm536 m] at e
  rw [perm024 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2088 (m : Model) : m.v 131 = m.v 188 → m.v 67 ≤ m.v 76 → False := by
  intro e alt
  rw [perm524 m, perm536 m] at e
  rw [perm124 m, perm136 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c2089 (m : Model) : m.v 18 = m.v 27 → m.v 67 = m.v 76 → False := by
  intro e e₂
  rw [perm024 m, perm036 m] at e
  rw [perm124 m, perm136 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2092 (m : Model) : m.v 20 = m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_eq_left

theorem c2093 (m : Model) : m.v 20 = m.v 25 → ¬ m.v 25 ≤ m.v 20 → False := neg_eq_right

theorem c2094 (m : Model) : m.v 20 = m.v 25 → m.outer 867 → m.v 69 ≤ m.v 74 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm126 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2097 (m : Model) : m.v 20 = m.v 25 → ¬ m.outer 867 → m.v 180 ≤ m.v 139 → False := by
  intro e p alt
  rw [perm026 m, perm034 m] at e
  rw [perm534 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2098 (m : Model) : m.v 69 = m.v 74 → ¬ m.v 69 ≤ m.v 74 → False := neg_eq_left

theorem c2099 (m : Model) : m.v 69 = m.v 74 → ¬ m.v 74 ≤ m.v 69 → False := neg_eq_right

theorem c2100 (m : Model) : m.v 69 = m.v 74 → m.outer 867 → m.v 25 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm126 m, perm134 m] at e
  rw [perm034 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2103 (m : Model) : m.v 69 = m.v 74 → ¬ m.outer 867 → m.v 180 ≤ m.v 139 → False := by
  intro e p alt
  rw [perm126 m, perm134 m] at e
  rw [perm534 m, perm526 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2104 (m : Model) : m.v 139 = m.v 180 → ¬ m.v 139 ≤ m.v 180 → False := neg_eq_left

theorem c2105 (m : Model) : m.v 139 = m.v 180 → ¬ m.v 180 ≤ m.v 139 → False := neg_eq_right

theorem c2110 (m : Model) : m.v 20 = m.v 25 → m.v 69 = m.v 74 → False := by
  intro e e₂
  rw [perm026 m, perm034 m] at e
  rw [perm126 m, perm134 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2111 (m : Model) : m.v 20 = m.v 25 → m.v 139 = m.v 180 → False := by
  intro e e₂
  rw [perm026 m, perm034 m] at e
  rw [perm526 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2112 (m : Model) : m.v 69 = m.v 74 → m.v 139 = m.v 180 → False := by
  intro e e₂
  rw [perm126 m, perm134 m] at e
  rw [perm526 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2113 (m : Model) : m.v 17 = m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_eq_left

theorem c2114 (m : Model) : m.v 17 = m.v 41 → ¬ m.v 41 ≤ m.v 17 → False := neg_eq_right

theorem c2115 (m : Model) : m.v 17 = m.v 41 → m.v 90 ≤ m.v 66 → False := by
  intro e alt
  rw [perm023 m, perm056 m] at e
  rw [perm156 m, perm123 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c2117 (m : Model) : m.v 66 = m.v 90 → ¬ m.v 66 ≤ m.v 90 → False := neg_eq_left

theorem c2118 (m : Model) : m.v 66 = m.v 90 → ¬ m.v 90 ≤ m.v 66 → False := neg_eq_right

theorem c2119 (m : Model) : m.v 66 = m.v 90 → m.v 17 ≤ m.v 41 → False := by
  intro e alt
  rw [perm123 m, perm156 m] at e
  rw [perm023 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c2121 (m : Model) : m.v 123 = m.v 237 → ¬ m.v 123 ≤ m.v 237 → False := neg_eq_left

theorem c2122 (m : Model) : m.v 123 = m.v 237 → ¬ m.v 237 ≤ m.v 123 → False := neg_eq_right

theorem c2123 (m : Model) : m.v 123 = m.v 237 → m.v 17 ≤ m.v 41 → False := by
  intro e alt
  rw [perm423 m, perm456 m] at e
  rw [perm023 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c2124 (m : Model) : m.v 123 = m.v 237 → m.v 66 ≤ m.v 90 → False := by
  intro e alt
  rw [perm423 m, perm456 m] at e
  rw [perm123 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c2125 (m : Model) : m.v 17 = m.v 41 → m.v 66 = m.v 90 → False := by
  intro e e₂
  rw [perm023 m, perm056 m] at e
  rw [perm123 m, perm156 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2128 (m : Model) : m.v 19 = m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_eq_left

theorem c2129 (m : Model) : m.v 19 = m.v 27 → ¬ m.v 27 ≤ m.v 19 → False := neg_eq_right

theorem c2130 (m : Model) : m.v 19 = m.v 27 → m.v 76 ≤ m.v 68 → False := by
  intro e alt
  rw [perm025 m, perm036 m] at e
  rw [perm136 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c2132 (m : Model) : m.v 68 = m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_eq_left

theorem c2133 (m : Model) : m.v 68 = m.v 76 → ¬ m.v 76 ≤ m.v 68 → False := neg_eq_right

theorem c2134 (m : Model) : m.v 68 = m.v 76 → m.v 19 ≤ m.v 27 → False := by
  intro e alt
  rw [perm125 m, perm136 m] at e
  rw [perm025 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c2136 (m : Model) : m.v 131 = m.v 181 → ¬ m.v 131 ≤ m.v 181 → False := neg_eq_left

theorem c2137 (m : Model) : m.v 131 = m.v 181 → ¬ m.v 181 ≤ m.v 131 → False := neg_eq_right

theorem c2138 (m : Model) : m.v 131 = m.v 181 → m.v 19 ≤ m.v 27 → False := by
  intro e alt
  rw [perm425 m, perm436 m] at e
  rw [perm025 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c2140 (m : Model) : m.v 19 = m.v 27 → m.v 68 = m.v 76 → False := by
  intro e e₂
  rw [perm025 m, perm036 m] at e
  rw [perm125 m, perm136 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2143 (m : Model) : m.v 20 = m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_eq_left

theorem c2144 (m : Model) : m.v 20 = m.v 26 → ¬ m.v 26 ≤ m.v 20 → False := neg_eq_right

theorem c2145 (m : Model) : m.v 20 = m.v 26 → m.outer 874 → m.v 69 ≤ m.v 75 → False := by
  intro e p alt
  rw [perm026 m, perm035 m] at e
  rw [perm126 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2146 (m : Model) : m.v 20 = m.v 26 → ¬ m.outer 874 → m.v 75 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm026 m, perm035 m] at e
  rw [perm135 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2148 (m : Model) : m.v 20 = m.v 26 → ¬ m.outer 874 → m.v 180 ≤ m.v 132 → False := by
  intro e p alt
  rw [perm026 m, perm035 m] at e
  rw [perm435 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2149 (m : Model) : m.v 69 = m.v 75 → ¬ m.v 69 ≤ m.v 75 → False := neg_eq_left

theorem c2150 (m : Model) : m.v 69 = m.v 75 → ¬ m.v 75 ≤ m.v 69 → False := neg_eq_right

theorem c2151 (m : Model) : m.v 69 = m.v 75 → m.outer 874 → m.v 26 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm126 m, perm135 m] at e
  rw [perm035 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2154 (m : Model) : m.v 69 = m.v 75 → ¬ m.outer 874 → m.v 180 ≤ m.v 132 → False := by
  intro e p alt
  rw [perm126 m, perm135 m] at e
  rw [perm435 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2155 (m : Model) : m.v 132 = m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_eq_left

theorem c2156 (m : Model) : m.v 132 = m.v 180 → ¬ m.v 180 ≤ m.v 132 → False := neg_eq_right

theorem c2157 (m : Model) : m.v 132 = m.v 180 → m.outer 874 → m.v 26 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm426 m, perm435 m] at e
  rw [perm035 m, perm026 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2158 (m : Model) : m.v 132 = m.v 180 → ¬ m.outer 874 → m.v 20 ≤ m.v 26 → False := by
  intro e p alt
  rw [perm426 m, perm435 m] at e
  rw [perm026 m, perm035 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2159 (m : Model) : m.v 132 = m.v 180 → m.outer 874 → m.v 75 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm426 m, perm435 m] at e
  rw [perm135 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2160 (m : Model) : m.v 132 = m.v 180 → ¬ m.outer 874 → m.v 69 ≤ m.v 75 → False := by
  intro e p alt
  rw [perm426 m, perm435 m] at e
  rw [perm126 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2161 (m : Model) : m.v 20 = m.v 26 → m.v 69 = m.v 75 → False := by
  intro e e₂
  rw [perm026 m, perm035 m] at e
  rw [perm126 m, perm135 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2162 (m : Model) : m.v 20 = m.v 26 → m.v 132 = m.v 180 → False := by
  intro e e₂
  rw [perm026 m, perm035 m] at e
  rw [perm426 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 4) (one_anchor (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2163 (m : Model) : m.v 69 = m.v 75 → m.v 132 = m.v 180 → False := by
  intro e e₂
  rw [perm126 m, perm135 m] at e
  rw [perm426 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2164 (m : Model) : m.v 18 = m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_eq_left

theorem c2165 (m : Model) : m.v 18 = m.v 41 → ¬ m.v 41 ≤ m.v 18 → False := neg_eq_right

theorem c2166 (m : Model) : m.v 18 = m.v 41 → m.v 90 ≤ m.v 67 → False := by
  intro e alt
  rw [perm024 m, perm056 m] at e
  rw [perm156 m, perm124 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2168 (m : Model) : m.v 67 = m.v 90 → ¬ m.v 67 ≤ m.v 90 → False := neg_eq_left

theorem c2169 (m : Model) : m.v 67 = m.v 90 → ¬ m.v 90 ≤ m.v 67 → False := neg_eq_right

theorem c2170 (m : Model) : m.v 67 = m.v 90 → m.v 18 ≤ m.v 41 → False := by
  intro e alt
  rw [perm124 m, perm156 m] at e
  rw [perm024 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2172 (m : Model) : m.v 123 = m.v 188 → ¬ m.v 123 ≤ m.v 188 → False := neg_eq_left

theorem c2173 (m : Model) : m.v 123 = m.v 188 → ¬ m.v 188 ≤ m.v 123 → False := neg_eq_right

theorem c2174 (m : Model) : m.v 123 = m.v 188 → m.v 18 ≤ m.v 41 → False := by
  intro e alt
  rw [perm324 m, perm356 m] at e
  rw [perm024 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2175 (m : Model) : m.v 123 = m.v 188 → m.v 67 ≤ m.v 90 → False := by
  intro e alt
  rw [perm324 m, perm356 m] at e
  rw [perm124 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2176 (m : Model) : m.v 18 = m.v 41 → m.v 67 = m.v 90 → False := by
  intro e e₂
  rw [perm024 m, perm056 m] at e
  rw [perm124 m, perm156 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2179 (m : Model) : m.v 19 = m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_eq_left

theorem c2180 (m : Model) : m.v 19 = m.v 34 → ¬ m.v 34 ≤ m.v 19 → False := neg_eq_right

theorem c2181 (m : Model) : m.v 19 = m.v 34 → m.v 83 ≤ m.v 68 → False := by
  intro e alt
  rw [perm025 m, perm046 m] at e
  rw [perm146 m, perm125 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2182 (m : Model) : m.v 19 = m.v 34 → m.v 181 ≤ m.v 124 → False := by
  intro e alt
  rw [perm025 m, perm046 m] at e
  rw [perm346 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2183 (m : Model) : m.v 68 = m.v 83 → ¬ m.v 68 ≤ m.v 83 → False := neg_eq_left

theorem c2184 (m : Model) : m.v 68 = m.v 83 → ¬ m.v 83 ≤ m.v 68 → False := neg_eq_right

theorem c2185 (m : Model) : m.v 68 = m.v 83 → m.v 19 ≤ m.v 34 → False := by
  intro e alt
  rw [perm125 m, perm146 m] at e
  rw [perm025 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2187 (m : Model) : m.v 124 = m.v 181 → ¬ m.v 124 ≤ m.v 181 → False := neg_eq_left

theorem c2188 (m : Model) : m.v 124 = m.v 181 → ¬ m.v 181 ≤ m.v 124 → False := neg_eq_right

theorem c2189 (m : Model) : m.v 124 = m.v 181 → m.v 19 ≤ m.v 34 → False := by
  intro e alt
  rw [perm325 m, perm346 m] at e
  rw [perm025 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2191 (m : Model) : m.v 19 = m.v 34 → m.v 68 = m.v 83 → False := by
  intro e e₂
  rw [perm025 m, perm046 m] at e
  rw [perm125 m, perm146 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2192 (m : Model) : m.v 19 = m.v 34 → m.v 124 = m.v 181 → False := by
  intro e e₂
  rw [perm025 m, perm046 m] at e
  rw [perm325 m, perm346 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2194 (m : Model) : m.v 20 = m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_eq_left

theorem c2195 (m : Model) : m.v 20 = m.v 33 → ¬ m.v 33 ≤ m.v 20 → False := neg_eq_right

theorem c2197 (m : Model) : m.v 20 = m.v 33 → ¬ m.outer 923 → m.v 82 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm026 m, perm045 m] at e
  rw [perm145 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2198 (m : Model) : m.v 20 = m.v 33 → m.outer 923 → m.v 125 ≤ m.v 180 → False := by
  intro e p alt
  rw [perm026 m, perm045 m] at e
  rw [perm326 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2200 (m : Model) : m.v 69 = m.v 82 → ¬ m.v 69 ≤ m.v 82 → False := neg_eq_left

theorem c2201 (m : Model) : m.v 69 = m.v 82 → ¬ m.v 82 ≤ m.v 69 → False := neg_eq_right

theorem c2203 (m : Model) : m.v 69 = m.v 82 → ¬ m.outer 923 → m.v 20 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm126 m, perm145 m] at e
  rw [perm026 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2204 (m : Model) : m.v 69 = m.v 82 → m.outer 923 → m.v 125 ≤ m.v 180 → False := by
  intro e p alt
  rw [perm126 m, perm145 m] at e
  rw [perm326 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2206 (m : Model) : m.v 125 = m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_eq_left

theorem c2207 (m : Model) : m.v 125 = m.v 180 → ¬ m.v 180 ≤ m.v 125 → False := neg_eq_right

theorem c2209 (m : Model) : m.v 125 = m.v 180 → ¬ m.outer 923 → m.v 20 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm326 m, perm345 m] at e
  rw [perm026 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2210 (m : Model) : m.v 125 = m.v 180 → m.outer 923 → m.v 82 ≤ m.v 69 → False := by
  intro e p alt
  rw [perm326 m, perm345 m] at e
  rw [perm145 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2212 (m : Model) : m.v 20 = m.v 33 → m.v 69 = m.v 82 → False := by
  intro e e₂
  rw [perm026 m, perm045 m] at e
  rw [perm126 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2213 (m : Model) : m.v 20 = m.v 33 → m.v 125 = m.v 180 → False := by
  intro e e₂
  rw [perm026 m, perm045 m] at e
  rw [perm326 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2214 (m : Model) : m.v 69 = m.v 82 → m.v 125 = m.v 180 → False := by
  intro e e₂
  rw [perm126 m, perm145 m] at e
  rw [perm326 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2215 (m : Model) : m.v 25 = m.v 41 → ¬ m.v 25 ≤ m.v 41 → False := neg_eq_left

theorem c2216 (m : Model) : m.v 25 = m.v 41 → ¬ m.v 41 ≤ m.v 25 → False := neg_eq_right

theorem c2217 (m : Model) : m.v 25 = m.v 41 → m.v 90 ≤ m.v 74 → False := by
  intro e alt
  rw [perm034 m, perm056 m] at e
  rw [perm156 m, perm134 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2219 (m : Model) : m.v 74 = m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_eq_left

theorem c2220 (m : Model) : m.v 74 = m.v 90 → ¬ m.v 90 ≤ m.v 74 → False := neg_eq_right

theorem c2221 (m : Model) : m.v 74 = m.v 90 → m.v 25 ≤ m.v 41 → False := by
  intro e alt
  rw [perm134 m, perm156 m] at e
  rw [perm034 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2222 (m : Model) : m.v 74 = m.v 90 → m.v 139 ≤ m.v 123 → False := by
  intro e alt
  rw [perm134 m, perm156 m] at e
  rw [perm256 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2223 (m : Model) : m.v 123 = m.v 139 → ¬ m.v 123 ≤ m.v 139 → False := neg_eq_left

theorem c2224 (m : Model) : m.v 123 = m.v 139 → ¬ m.v 139 ≤ m.v 123 → False := neg_eq_right

theorem c2225 (m : Model) : m.v 123 = m.v 139 → m.v 25 ≤ m.v 41 → False := by
  intro e alt
  rw [perm234 m, perm256 m] at e
  rw [perm034 m, perm056 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2226 (m : Model) : m.v 123 = m.v 139 → m.v 74 ≤ m.v 90 → False := by
  intro e alt
  rw [perm234 m, perm256 m] at e
  rw [perm134 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c2230 (m : Model) : m.v 26 = m.v 34 → ¬ m.v 26 ≤ m.v 34 → False := neg_eq_left

theorem c2231 (m : Model) : m.v 26 = m.v 34 → ¬ m.v 34 ≤ m.v 26 → False := neg_eq_right

theorem c2232 (m : Model) : m.v 26 = m.v 34 → m.v 83 ≤ m.v 75 → False := by
  intro e alt
  rw [perm035 m, perm046 m] at e
  rw [perm146 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2234 (m : Model) : m.v 75 = m.v 83 → ¬ m.v 75 ≤ m.v 83 → False := neg_eq_left

theorem c2235 (m : Model) : m.v 75 = m.v 83 → ¬ m.v 83 ≤ m.v 75 → False := neg_eq_right

theorem c2236 (m : Model) : m.v 75 = m.v 83 → m.v 26 ≤ m.v 34 → False := by
  intro e alt
  rw [perm135 m, perm146 m] at e
  rw [perm035 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2238 (m : Model) : m.v 124 = m.v 132 → ¬ m.v 124 ≤ m.v 132 → False := neg_eq_left

theorem c2239 (m : Model) : m.v 124 = m.v 132 → ¬ m.v 132 ≤ m.v 124 → False := neg_eq_right

theorem c2240 (m : Model) : m.v 124 = m.v 132 → m.v 26 ≤ m.v 34 → False := by
  intro e alt
  rw [perm235 m, perm246 m] at e
  rw [perm035 m, perm046 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2241 (m : Model) : m.v 124 = m.v 132 → m.v 75 ≤ m.v 83 → False := by
  intro e alt
  rw [perm235 m, perm246 m] at e
  rw [perm135 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c2242 (m : Model) : m.v 26 = m.v 34 → m.v 75 = m.v 83 → False := by
  intro e e₂
  rw [perm035 m, perm046 m] at e
  rw [perm135 m, perm146 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2245 (m : Model) : m.v 27 = m.v 33 → ¬ m.v 27 ≤ m.v 33 → False := neg_eq_left

theorem c2246 (m : Model) : m.v 27 = m.v 33 → ¬ m.v 33 ≤ m.v 27 → False := neg_eq_right

theorem c2247 (m : Model) : m.v 27 = m.v 33 → m.outer 1266 → m.v 76 ≤ m.v 82 → False := by
  intro e p alt
  rw [perm036 m, perm045 m] at e
  rw [perm136 m, perm145 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2248 (m : Model) : m.v 27 = m.v 33 → ¬ m.outer 1266 → m.v 82 ≤ m.v 76 → False := by
  intro e p alt
  rw [perm036 m, perm045 m] at e
  rw [perm145 m, perm136 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2249 (m : Model) : m.v 27 = m.v 33 → m.outer 1266 → m.v 125 ≤ m.v 131 → False := by
  intro e p alt
  rw [perm036 m, perm045 m] at e
  rw [perm236 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2250 (m : Model) : m.v 27 = m.v 33 → ¬ m.outer 1266 → m.v 131 ≤ m.v 125 → False := by
  intro e p alt
  rw [perm036 m, perm045 m] at e
  rw [perm245 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2251 (m : Model) : m.v 76 = m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_eq_left

theorem c2252 (m : Model) : m.v 76 = m.v 82 → ¬ m.v 82 ≤ m.v 76 → False := neg_eq_right

theorem c2253 (m : Model) : m.v 76 = m.v 82 → m.outer 1266 → m.v 33 ≤ m.v 27 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm045 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2254 (m : Model) : m.v 76 = m.v 82 → ¬ m.outer 1266 → m.v 27 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm036 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 1))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2255 (m : Model) : m.v 76 = m.v 82 → m.outer 1266 → m.v 125 ≤ m.v 131 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm236 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c2256 (m : Model) : m.v 76 = m.v 82 → ¬ m.outer 1266 → m.v 131 ≤ m.v 125 → False := by
  intro e p alt
  rw [perm136 m, perm145 m] at e
  rw [perm245 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2257 (m : Model) : m.v 125 = m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_eq_left

theorem c2258 (m : Model) : m.v 125 = m.v 131 → ¬ m.v 131 ≤ m.v 125 → False := neg_eq_right

theorem c2259 (m : Model) : m.v 125 = m.v 131 → m.outer 1266 → m.v 33 ≤ m.v 27 → False := by
  intro e p alt
  rw [perm236 m, perm245 m] at e
  rw [perm045 m, perm036 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2260 (m : Model) : m.v 125 = m.v 131 → ¬ m.outer 1266 → m.v 27 ≤ m.v 33 → False := by
  intro e p alt
  rw [perm236 m, perm245 m] at e
  rw [perm036 m, perm045 m] at alt
  apply strict_cross (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2261 (m : Model) : m.v 125 = m.v 131 → m.outer 1266 → m.v 82 ≤ m.v 76 → False := by
  intro e p alt
  rw [perm236 m, perm245 m] at e
  rw [perm145 m, perm136 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c2262 (m : Model) : m.v 125 = m.v 131 → ¬ m.outer 1266 → m.v 76 ≤ m.v 82 → False := by
  intro e p alt
  rw [perm236 m, perm245 m] at e
  rw [perm136 m, perm145 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c2263 (m : Model) : m.v 27 = m.v 33 → m.v 76 = m.v 82 → False := by
  intro e e₂
  rw [perm036 m, perm045 m] at e
  rw [perm136 m, perm145 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2264 (m : Model) : m.v 27 = m.v 33 → m.v 125 = m.v 131 → False := by
  intro e e₂
  rw [perm036 m, perm045 m] at e
  rw [perm236 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2265 (m : Model) : m.v 76 = m.v 82 → m.v 125 = m.v 131 → False := by
  intro e e₂
  rw [perm136 m, perm145 m] at e
  rw [perm236 m, perm245 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c2266 (m : Model) : ¬ m.v 11 = m.v 123 → ¬ m.v 18 = m.v 74 → ¬ m.v 25 = m.v 67 → ¬ m.v 10 = m.v 123 → ¬ m.v 17 = m.v 74 → ¬ m.v 25 = m.v 66 → ¬ m.v 9 = m.v 123 → ¬ m.v 17 = m.v 67 → ¬ m.v 18 = m.v 66 → ¬ m.v 9 = m.v 74 → ¬ m.v 10 = m.v 67 → ¬ m.v 11 = m.v 66 → ¬ m.v 9 = m.v 25 → ¬ m.v 10 = m.v 18 → ¬ m.v 11 = m.v 17 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2267 (m : Model) : ¬ m.v 12 = m.v 124 → ¬ m.v 19 = m.v 75 → ¬ m.v 26 = m.v 68 → ¬ m.v 10 = m.v 124 → ¬ m.v 17 = m.v 75 → ¬ m.v 26 = m.v 66 → ¬ m.v 9 = m.v 124 → ¬ m.v 17 = m.v 68 → ¬ m.v 19 = m.v 66 → ¬ m.v 9 = m.v 75 → ¬ m.v 10 = m.v 68 → ¬ m.v 12 = m.v 66 → ¬ m.v 9 = m.v 26 → ¬ m.v 10 = m.v 19 → ¬ m.v 12 = m.v 17 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 3, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2268 (m : Model) : ¬ m.v 13 = m.v 125 → ¬ m.v 20 = m.v 76 → ¬ m.v 27 = m.v 69 → ¬ m.v 10 = m.v 125 → ¬ m.v 17 = m.v 76 → ¬ m.v 27 = m.v 66 → ¬ m.v 9 = m.v 125 → ¬ m.v 17 = m.v 69 → ¬ m.v 20 = m.v 66 → ¬ m.v 9 = m.v 76 → ¬ m.v 10 = m.v 69 → ¬ m.v 13 = m.v 66 → ¬ m.v 9 = m.v 27 → ¬ m.v 10 = m.v 20 → ¬ m.v 13 = m.v 17 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 3, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2269 (m : Model) : ¬ m.v 12 = m.v 131 → ¬ m.v 19 = m.v 82 → ¬ m.v 33 = m.v 68 → ¬ m.v 11 = m.v 131 → ¬ m.v 18 = m.v 82 → ¬ m.v 33 = m.v 67 → ¬ m.v 9 = m.v 131 → ¬ m.v 18 = m.v 68 → ¬ m.v 19 = m.v 67 → ¬ m.v 9 = m.v 82 → ¬ m.v 11 = m.v 68 → ¬ m.v 12 = m.v 67 → ¬ m.v 9 = m.v 33 → ¬ m.v 11 = m.v 19 → ¬ m.v 12 = m.v 18 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2270 (m : Model) : ¬ m.v 13 = m.v 132 → ¬ m.v 20 = m.v 83 → ¬ m.v 34 = m.v 69 → ¬ m.v 11 = m.v 132 → ¬ m.v 18 = m.v 83 → ¬ m.v 34 = m.v 67 → ¬ m.v 9 = m.v 132 → ¬ m.v 18 = m.v 69 → ¬ m.v 20 = m.v 67 → ¬ m.v 9 = m.v 83 → ¬ m.v 11 = m.v 69 → ¬ m.v 13 = m.v 67 → ¬ m.v 9 = m.v 34 → ¬ m.v 11 = m.v 20 → ¬ m.v 13 = m.v 18 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2271 (m : Model) : ¬ m.v 13 = m.v 139 → ¬ m.v 20 = m.v 90 → ¬ m.v 41 = m.v 69 → ¬ m.v 12 = m.v 139 → ¬ m.v 19 = m.v 90 → ¬ m.v 41 = m.v 68 → ¬ m.v 9 = m.v 139 → ¬ m.v 19 = m.v 69 → ¬ m.v 20 = m.v 68 → ¬ m.v 9 = m.v 90 → ¬ m.v 12 = m.v 69 → ¬ m.v 13 = m.v 68 → ¬ m.v 9 = m.v 41 → ¬ m.v 12 = m.v 20 → ¬ m.v 13 = m.v 19 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2272 (m : Model) : ¬ m.v 12 = m.v 180 → ¬ m.v 26 = m.v 82 → ¬ m.v 33 = m.v 75 → ¬ m.v 11 = m.v 180 → ¬ m.v 25 = m.v 82 → ¬ m.v 33 = m.v 74 → ¬ m.v 10 = m.v 180 → ¬ m.v 25 = m.v 75 → ¬ m.v 26 = m.v 74 → ¬ m.v 10 = m.v 82 → ¬ m.v 11 = m.v 75 → ¬ m.v 12 = m.v 74 → ¬ m.v 10 = m.v 33 → ¬ m.v 11 = m.v 26 → ¬ m.v 12 = m.v 25 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 3, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2273 (m : Model) : ¬ m.v 13 = m.v 181 → ¬ m.v 27 = m.v 83 → ¬ m.v 34 = m.v 76 → ¬ m.v 11 = m.v 181 → ¬ m.v 25 = m.v 83 → ¬ m.v 34 = m.v 74 → ¬ m.v 10 = m.v 181 → ¬ m.v 25 = m.v 76 → ¬ m.v 27 = m.v 74 → ¬ m.v 10 = m.v 83 → ¬ m.v 11 = m.v 76 → ¬ m.v 13 = m.v 74 → ¬ m.v 10 = m.v 34 → ¬ m.v 11 = m.v 27 → ¬ m.v 13 = m.v 25 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 3, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2274 (m : Model) : ¬ m.v 13 = m.v 188 → ¬ m.v 27 = m.v 90 → ¬ m.v 41 = m.v 76 → ¬ m.v 12 = m.v 188 → ¬ m.v 26 = m.v 90 → ¬ m.v 41 = m.v 75 → ¬ m.v 10 = m.v 188 → ¬ m.v 26 = m.v 76 → ¬ m.v 27 = m.v 75 → ¬ m.v 10 = m.v 90 → ¬ m.v 12 = m.v 76 → ¬ m.v 13 = m.v 75 → ¬ m.v 10 = m.v 41 → ¬ m.v 12 = m.v 27 → ¬ m.v 13 = m.v 26 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 3, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2275 (m : Model) : ¬ m.v 13 = m.v 237 → ¬ m.v 34 = m.v 90 → ¬ m.v 41 = m.v 83 → ¬ m.v 12 = m.v 237 → ¬ m.v 33 = m.v 90 → ¬ m.v 41 = m.v 82 → ¬ m.v 11 = m.v 237 → ¬ m.v 33 = m.v 83 → ¬ m.v 34 = m.v 82 → ¬ m.v 11 = m.v 90 → ¬ m.v 12 = m.v 83 → ¬ m.v 13 = m.v 82 → ¬ m.v 11 = m.v 41 → ¬ m.v 12 = m.v 34 → ¬ m.v 13 = m.v 33 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 1, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2276 (m : Model) : ¬ m.v 19 = m.v 180 → ¬ m.v 26 = m.v 131 → ¬ m.v 33 = m.v 124 → ¬ m.v 18 = m.v 180 → ¬ m.v 25 = m.v 131 → ¬ m.v 33 = m.v 123 → ¬ m.v 17 = m.v 180 → ¬ m.v 25 = m.v 124 → ¬ m.v 26 = m.v 123 → ¬ m.v 17 = m.v 131 → ¬ m.v 18 = m.v 124 → ¬ m.v 19 = m.v 123 → ¬ m.v 17 = m.v 33 → ¬ m.v 18 = m.v 26 → ¬ m.v 19 = m.v 25 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 2, 3, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2277 (m : Model) : ¬ m.v 20 = m.v 181 → ¬ m.v 27 = m.v 132 → ¬ m.v 34 = m.v 125 → ¬ m.v 18 = m.v 181 → ¬ m.v 25 = m.v 132 → ¬ m.v 34 = m.v 123 → ¬ m.v 17 = m.v 181 → ¬ m.v 25 = m.v 125 → ¬ m.v 27 = m.v 123 → ¬ m.v 17 = m.v 132 → ¬ m.v 18 = m.v 125 → ¬ m.v 20 = m.v 123 → ¬ m.v 17 = m.v 34 → ¬ m.v 18 = m.v 27 → ¬ m.v 20 = m.v 25 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 2, 3, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2278 (m : Model) : ¬ m.v 20 = m.v 188 → ¬ m.v 27 = m.v 139 → ¬ m.v 41 = m.v 125 → ¬ m.v 19 = m.v 188 → ¬ m.v 26 = m.v 139 → ¬ m.v 41 = m.v 124 → ¬ m.v 17 = m.v 188 → ¬ m.v 26 = m.v 125 → ¬ m.v 27 = m.v 124 → ¬ m.v 17 = m.v 139 → ¬ m.v 19 = m.v 125 → ¬ m.v 20 = m.v 124 → ¬ m.v 17 = m.v 41 → ¬ m.v 19 = m.v 27 → ¬ m.v 20 = m.v 26 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 2, 3, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2279 (m : Model) : ¬ m.v 20 = m.v 237 → ¬ m.v 34 = m.v 139 → ¬ m.v 41 = m.v 132 → ¬ m.v 19 = m.v 237 → ¬ m.v 33 = m.v 139 → ¬ m.v 41 = m.v 131 → ¬ m.v 18 = m.v 237 → ¬ m.v 33 = m.v 132 → ¬ m.v 34 = m.v 131 → ¬ m.v 18 = m.v 139 → ¬ m.v 19 = m.v 132 → ¬ m.v 20 = m.v 131 → ¬ m.v 18 = m.v 41 → ¬ m.v 19 = m.v 34 → ¬ m.v 20 = m.v 33 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 2, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2280 (m : Model) : ¬ m.v 27 = m.v 237 → ¬ m.v 34 = m.v 188 → ¬ m.v 41 = m.v 181 → ¬ m.v 26 = m.v 237 → ¬ m.v 33 = m.v 188 → ¬ m.v 41 = m.v 180 → ¬ m.v 25 = m.v 237 → ¬ m.v 33 = m.v 181 → ¬ m.v 34 = m.v 180 → ¬ m.v 25 = m.v 188 → ¬ m.v 26 = m.v 181 → ¬ m.v 27 = m.v 180 → ¬ m.v 25 = m.v 41 → ¬ m.v 26 = m.v 34 → ¬ m.v 27 = m.v 33 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![0, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2281 (m : Model) : ¬ m.v 68 = m.v 180 → ¬ m.v 75 = m.v 131 → ¬ m.v 82 = m.v 124 → ¬ m.v 67 = m.v 180 → ¬ m.v 74 = m.v 131 → ¬ m.v 82 = m.v 123 → ¬ m.v 66 = m.v 180 → ¬ m.v 74 = m.v 124 → ¬ m.v 75 = m.v 123 → ¬ m.v 66 = m.v 131 → ¬ m.v 67 = m.v 124 → ¬ m.v 68 = m.v 123 → ¬ m.v 66 = m.v 82 → ¬ m.v 67 = m.v 75 → ¬ m.v 68 = m.v 74 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![1, 2, 3, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2282 (m : Model) : ¬ m.v 69 = m.v 181 → ¬ m.v 76 = m.v 132 → ¬ m.v 83 = m.v 125 → ¬ m.v 67 = m.v 181 → ¬ m.v 74 = m.v 132 → ¬ m.v 83 = m.v 123 → ¬ m.v 66 = m.v 181 → ¬ m.v 74 = m.v 125 → ¬ m.v 76 = m.v 123 → ¬ m.v 66 = m.v 132 → ¬ m.v 67 = m.v 125 → ¬ m.v 69 = m.v 123 → ¬ m.v 66 = m.v 83 → ¬ m.v 67 = m.v 76 → ¬ m.v 69 = m.v 74 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![1, 2, 3, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2283 (m : Model) : ¬ m.v 69 = m.v 188 → ¬ m.v 76 = m.v 139 → ¬ m.v 90 = m.v 125 → ¬ m.v 68 = m.v 188 → ¬ m.v 75 = m.v 139 → ¬ m.v 90 = m.v 124 → ¬ m.v 66 = m.v 188 → ¬ m.v 75 = m.v 125 → ¬ m.v 76 = m.v 124 → ¬ m.v 66 = m.v 139 → ¬ m.v 68 = m.v 125 → ¬ m.v 69 = m.v 124 → ¬ m.v 66 = m.v 90 → ¬ m.v 68 = m.v 76 → ¬ m.v 69 = m.v 75 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![1, 2, 3, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2284 (m : Model) : ¬ m.v 69 = m.v 237 → ¬ m.v 83 = m.v 139 → ¬ m.v 90 = m.v 132 → ¬ m.v 68 = m.v 237 → ¬ m.v 82 = m.v 139 → ¬ m.v 90 = m.v 131 → ¬ m.v 67 = m.v 237 → ¬ m.v 82 = m.v 132 → ¬ m.v 83 = m.v 131 → ¬ m.v 67 = m.v 139 → ¬ m.v 68 = m.v 132 → ¬ m.v 69 = m.v 131 → ¬ m.v 67 = m.v 90 → ¬ m.v 68 = m.v 83 → ¬ m.v 69 = m.v 82 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![1, 2, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2285 (m : Model) : ¬ m.v 76 = m.v 237 → ¬ m.v 83 = m.v 188 → ¬ m.v 90 = m.v 181 → ¬ m.v 75 = m.v 237 → ¬ m.v 82 = m.v 188 → ¬ m.v 90 = m.v 180 → ¬ m.v 74 = m.v 237 → ¬ m.v 82 = m.v 181 → ¬ m.v 83 = m.v 180 → ¬ m.v 74 = m.v 188 → ¬ m.v 75 = m.v 181 → ¬ m.v 76 = m.v 180 → ¬ m.v 74 = m.v 90 → ¬ m.v 75 = m.v 83 → ¬ m.v 76 = m.v 82 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![1, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2286 (m : Model) : ¬ m.v 125 = m.v 237 → ¬ m.v 132 = m.v 188 → ¬ m.v 139 = m.v 181 → ¬ m.v 124 = m.v 237 → ¬ m.v 131 = m.v 188 → ¬ m.v 139 = m.v 180 → ¬ m.v 123 = m.v 237 → ¬ m.v 131 = m.v 181 → ¬ m.v 132 = m.v 180 → ¬ m.v 123 = m.v 188 → ¬ m.v 124 = m.v 181 → ¬ m.v 125 = m.v 180 → ¬ m.v 123 = m.v 139 → ¬ m.v 124 = m.v 132 → ¬ m.v 125 = m.v 131 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 7 := ![2, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) (nonunit_comp m.nu hv.injective) hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c2287 (m : Model) : ¬ m.v 9 ≤ m.v 10 → ¬ m.v 10 ≤ m.v 9 → False := neg_total

theorem c2288 (m : Model) : ¬ m.v 9 ≤ m.v 11 → ¬ m.v 11 ≤ m.v 9 → False := neg_total

theorem c2289 (m : Model) : ¬ m.v 9 ≤ m.v 12 → ¬ m.v 12 ≤ m.v 9 → False := neg_total

theorem c2290 (m : Model) : ¬ m.v 9 ≤ m.v 13 → ¬ m.v 13 ≤ m.v 9 → False := neg_total

theorem c2291 (m : Model) : ¬ m.v 9 ≤ m.v 17 → ¬ m.v 17 ≤ m.v 9 → False := neg_total

theorem c2292 (m : Model) : ¬ m.v 9 ≤ m.v 18 → ¬ m.v 18 ≤ m.v 9 → False := neg_total

theorem c2293 (m : Model) : ¬ m.v 9 ≤ m.v 19 → ¬ m.v 19 ≤ m.v 9 → False := neg_total

theorem c2294 (m : Model) : ¬ m.v 9 ≤ m.v 20 → ¬ m.v 20 ≤ m.v 9 → False := neg_total

theorem c2298 (m : Model) : ¬ m.v 9 ≤ m.v 33 → ¬ m.v 33 ≤ m.v 9 → False := neg_total

theorem c2299 (m : Model) : ¬ m.v 9 ≤ m.v 34 → ¬ m.v 34 ≤ m.v 9 → False := neg_total

theorem c2301 (m : Model) : ¬ m.v 9 ≤ m.v 66 → ¬ m.v 66 ≤ m.v 9 → False := neg_total

theorem c2302 (m : Model) : ¬ m.v 9 ≤ m.v 67 → ¬ m.v 67 ≤ m.v 9 → False := neg_total

theorem c2304 (m : Model) : ¬ m.v 9 ≤ m.v 69 → ¬ m.v 69 ≤ m.v 9 → False := neg_total

theorem c2317 (m : Model) : ¬ m.v 10 ≤ m.v 11 → ¬ m.v 11 ≤ m.v 10 → False := neg_total

theorem c2318 (m : Model) : ¬ m.v 10 ≤ m.v 12 → ¬ m.v 12 ≤ m.v 10 → False := neg_total

theorem c2319 (m : Model) : ¬ m.v 10 ≤ m.v 13 → ¬ m.v 13 ≤ m.v 10 → False := neg_total

theorem c2320 (m : Model) : ¬ m.v 10 ≤ m.v 17 → ¬ m.v 17 ≤ m.v 10 → False := neg_total

theorem c2324 (m : Model) : ¬ m.v 10 ≤ m.v 25 → ¬ m.v 25 ≤ m.v 10 → False := neg_total

theorem c2325 (m : Model) : ¬ m.v 10 ≤ m.v 26 → ¬ m.v 26 ≤ m.v 10 → False := neg_total

theorem c2326 (m : Model) : ¬ m.v 10 ≤ m.v 27 → ¬ m.v 27 ≤ m.v 10 → False := neg_total

theorem c2328 (m : Model) : ¬ m.v 10 ≤ m.v 34 → ¬ m.v 34 ≤ m.v 10 → False := neg_total

theorem c2329 (m : Model) : ¬ m.v 10 ≤ m.v 41 → ¬ m.v 41 ≤ m.v 10 → False := neg_total

theorem c2330 (m : Model) : ¬ m.v 10 ≤ m.v 66 → ¬ m.v 66 ≤ m.v 10 → False := neg_total

theorem c2334 (m : Model) : ¬ m.v 10 ≤ m.v 74 → ¬ m.v 74 ≤ m.v 10 → False := neg_total

theorem c2335 (m : Model) : ¬ m.v 10 ≤ m.v 75 → ¬ m.v 75 ≤ m.v 10 → False := neg_total

theorem c2336 (m : Model) : ¬ m.v 10 ≤ m.v 76 → ¬ m.v 76 ≤ m.v 10 → False := neg_total

theorem c2337 (m : Model) : ¬ m.v 10 ≤ m.v 82 → ¬ m.v 82 ≤ m.v 10 → False := neg_total

theorem c2343 (m : Model) : ¬ m.v 10 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 10 → False := neg_total

theorem c2344 (m : Model) : ¬ m.v 10 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 10 → False := neg_total

theorem c2346 (m : Model) : ¬ m.v 11 ≤ m.v 12 → ¬ m.v 12 ≤ m.v 11 → False := neg_total

theorem c2347 (m : Model) : ¬ m.v 11 ≤ m.v 13 → ¬ m.v 13 ≤ m.v 11 → False := neg_total

theorem c2348 (m : Model) : ¬ m.v 11 ≤ m.v 17 → ¬ m.v 17 ≤ m.v 11 → False := neg_total

theorem c2349 (m : Model) : ¬ m.v 11 ≤ m.v 18 → ¬ m.v 18 ≤ m.v 11 → False := neg_total

theorem c2350 (m : Model) : ¬ m.v 11 ≤ m.v 19 → ¬ m.v 19 ≤ m.v 11 → False := neg_total

theorem c2352 (m : Model) : ¬ m.v 11 ≤ m.v 25 → ¬ m.v 25 ≤ m.v 11 → False := neg_total

theorem c2354 (m : Model) : ¬ m.v 11 ≤ m.v 27 → ¬ m.v 27 ≤ m.v 11 → False := neg_total

theorem c2355 (m : Model) : ¬ m.v 11 ≤ m.v 33 → ¬ m.v 33 ≤ m.v 11 → False := neg_total

theorem c2356 (m : Model) : ¬ m.v 11 ≤ m.v 34 → ¬ m.v 34 ≤ m.v 11 → False := neg_total

theorem c2357 (m : Model) : ¬ m.v 11 ≤ m.v 41 → ¬ m.v 41 ≤ m.v 11 → False := neg_total

theorem c2359 (m : Model) : ¬ m.v 11 ≤ m.v 67 → ¬ m.v 67 ≤ m.v 11 → False := neg_total

theorem c2362 (m : Model) : ¬ m.v 11 ≤ m.v 74 → ¬ m.v 74 ≤ m.v 11 → False := neg_total

theorem c2364 (m : Model) : ¬ m.v 11 ≤ m.v 76 → ¬ m.v 76 ≤ m.v 11 → False := neg_total

theorem c2365 (m : Model) : ¬ m.v 11 ≤ m.v 82 → ¬ m.v 82 ≤ m.v 11 → False := neg_total

theorem c2366 (m : Model) : ¬ m.v 11 ≤ m.v 83 → ¬ m.v 83 ≤ m.v 11 → False := neg_total

theorem c2368 (m : Model) : ¬ m.v 11 ≤ m.v 123 → ¬ m.v 123 ≤ m.v 11 → False := neg_total

theorem c2369 (m : Model) : ¬ m.v 11 ≤ m.v 131 → ¬ m.v 131 ≤ m.v 11 → False := neg_total

theorem c2371 (m : Model) : ¬ m.v 11 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 11 → False := neg_total

theorem c2372 (m : Model) : ¬ m.v 11 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 11 → False := neg_total

theorem c2374 (m : Model) : ¬ m.v 12 ≤ m.v 13 → ¬ m.v 13 ≤ m.v 12 → False := neg_total

theorem c2375 (m : Model) : ¬ m.v 12 ≤ m.v 17 → ¬ m.v 17 ≤ m.v 12 → False := neg_total

theorem c2377 (m : Model) : ¬ m.v 12 ≤ m.v 19 → ¬ m.v 19 ≤ m.v 12 → False := neg_total

theorem c2378 (m : Model) : ¬ m.v 12 ≤ m.v 20 → ¬ m.v 20 ≤ m.v 12 → False := neg_total

theorem c2379 (m : Model) : ¬ m.v 12 ≤ m.v 25 → ¬ m.v 25 ≤ m.v 12 → False := neg_total

theorem c2380 (m : Model) : ¬ m.v 12 ≤ m.v 26 → ¬ m.v 26 ≤ m.v 12 → False := neg_total

theorem c2381 (m : Model) : ¬ m.v 12 ≤ m.v 27 → ¬ m.v 27 ≤ m.v 12 → False := neg_total

theorem c2382 (m : Model) : ¬ m.v 12 ≤ m.v 33 → ¬ m.v 33 ≤ m.v 12 → False := neg_total

theorem c2384 (m : Model) : ¬ m.v 12 ≤ m.v 41 → ¬ m.v 41 ≤ m.v 12 → False := neg_total

theorem c2385 (m : Model) : ¬ m.v 12 ≤ m.v 66 → ¬ m.v 66 ≤ m.v 12 → False := neg_total

theorem c2386 (m : Model) : ¬ m.v 12 ≤ m.v 67 → ¬ m.v 67 ≤ m.v 12 → False := neg_total

theorem c2387 (m : Model) : ¬ m.v 12 ≤ m.v 68 → ¬ m.v 68 ≤ m.v 12 → False := neg_total

theorem c2388 (m : Model) : ¬ m.v 12 ≤ m.v 69 → ¬ m.v 69 ≤ m.v 12 → False := neg_total

theorem c2390 (m : Model) : ¬ m.v 12 ≤ m.v 75 → ¬ m.v 75 ≤ m.v 12 → False := neg_total

theorem c2392 (m : Model) : ¬ m.v 12 ≤ m.v 82 → ¬ m.v 82 ≤ m.v 12 → False := neg_total

theorem c2393 (m : Model) : ¬ m.v 12 ≤ m.v 83 → ¬ m.v 83 ≤ m.v 12 → False := neg_total

theorem c2394 (m : Model) : ¬ m.v 12 ≤ m.v 90 → ¬ m.v 90 ≤ m.v 12 → False := neg_total

theorem c2395 (m : Model) : ¬ m.v 12 ≤ m.v 124 → ¬ m.v 124 ≤ m.v 12 → False := neg_total

theorem c2397 (m : Model) : ¬ m.v 12 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 12 → False := neg_total

theorem c2398 (m : Model) : ¬ m.v 12 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 12 → False := neg_total

theorem c2399 (m : Model) : ¬ m.v 12 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 12 → False := neg_total

theorem c2401 (m : Model) : ¬ m.v 13 ≤ m.v 17 → ¬ m.v 17 ≤ m.v 13 → False := neg_total

theorem c2402 (m : Model) : ¬ m.v 13 ≤ m.v 18 → ¬ m.v 18 ≤ m.v 13 → False := neg_total

theorem c2403 (m : Model) : ¬ m.v 13 ≤ m.v 19 → ¬ m.v 19 ≤ m.v 13 → False := neg_total

theorem c2404 (m : Model) : ¬ m.v 13 ≤ m.v 20 → ¬ m.v 20 ≤ m.v 13 → False := neg_total

theorem c2405 (m : Model) : ¬ m.v 13 ≤ m.v 25 → ¬ m.v 25 ≤ m.v 13 → False := neg_total

theorem c2406 (m : Model) : ¬ m.v 13 ≤ m.v 26 → ¬ m.v 26 ≤ m.v 13 → False := neg_total


end RectangularCircumradii.Signed.SevenMix
