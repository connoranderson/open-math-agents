import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c875 (m : Model) : m.v 26 = m.v 74 → ¬ m.v 74 ≤ m.v 26 → False := neg_eq_right

theorem c876 (m : Model) : m.v 26 = m.v 74 → m.outer 82 → m.v 67 ≤ m.v 19 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm214 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c879 (m : Model) : m.v 26 = m.v 74 → ¬ m.outer 82 → m.v 83 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm614 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c880 (m : Model) : m.v 41 = m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_eq_left

theorem c881 (m : Model) : m.v 41 = m.v 83 → ¬ m.v 83 ≤ m.v 41 → False := neg_eq_right

theorem c884 (m : Model) : m.v 41 = m.v 83 → m.outer 82 → m.v 74 ≤ m.v 26 → False := by
  intro e p alt
  rw [perm605 m, perm614 m] at e
  rw [perm314 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c886 (m : Model) : m.v 19 = m.v 67 → m.v 26 = m.v 74 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm305 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c889 (m : Model) : m.v 9 = m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_eq_left

theorem c890 (m : Model) : m.v 9 = m.v 132 → ¬ m.v 132 ≤ m.v 9 → False := neg_eq_right

theorem c891 (m : Model) : m.v 9 = m.v 132 → m.v 181 ≤ m.v 10 → False := by
  intro e alt
  rw [perm201 m, perm246 m] at e
  rw [perm346 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c893 (m : Model) : m.v 10 = m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_eq_left

theorem c894 (m : Model) : m.v 10 = m.v 181 → ¬ m.v 181 ≤ m.v 10 → False := neg_eq_right

theorem c895 (m : Model) : m.v 10 = m.v 181 → m.v 9 ≤ m.v 132 → False := by
  intro e alt
  rw [perm301 m, perm346 m] at e
  rw [perm201 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c896 (m : Model) : m.v 10 = m.v 181 → m.v 237 ≤ m.v 12 → False := by
  intro e alt
  rw [perm301 m, perm346 m] at e
  rw [perm546 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c897 (m : Model) : m.v 12 = m.v 237 → ¬ m.v 12 ≤ m.v 237 → False := neg_eq_left

theorem c898 (m : Model) : m.v 12 = m.v 237 → ¬ m.v 237 ≤ m.v 12 → False := neg_eq_right

theorem c900 (m : Model) : m.v 12 = m.v 237 → m.v 10 ≤ m.v 181 → False := by
  intro e alt
  rw [perm501 m, perm546 m] at e
  rw [perm301 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c901 (m : Model) : m.v 9 = m.v 132 → m.v 10 = m.v 181 → False := by
  intro e e₂
  rw [perm201 m, perm246 m] at e
  rw [perm301 m, perm346 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c903 (m : Model) : m.v 10 = m.v 181 → m.v 12 = m.v 237 → False := by
  intro e e₂
  rw [perm301 m, perm346 m] at e
  rw [perm501 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c904 (m : Model) : m.v 18 = m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_eq_left

theorem c905 (m : Model) : m.v 18 = m.v 69 → ¬ m.v 69 ≤ m.v 18 → False := neg_eq_right

theorem c906 (m : Model) : m.v 18 = m.v 69 → m.v 76 ≤ m.v 25 → False := by
  intro e alt
  rw [perm204 m, perm216 m] at e
  rw [perm316 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c908 (m : Model) : m.v 25 = m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_eq_left

theorem c909 (m : Model) : m.v 25 = m.v 76 → ¬ m.v 76 ≤ m.v 25 → False := neg_eq_right

theorem c910 (m : Model) : m.v 25 = m.v 76 → m.v 18 ≤ m.v 69 → False := by
  intro e alt
  rw [perm304 m, perm316 m] at e
  rw [perm204 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c911 (m : Model) : m.v 25 = m.v 76 → m.v 90 ≤ m.v 33 → False := by
  intro e alt
  rw [perm304 m, perm316 m] at e
  rw [perm516 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c912 (m : Model) : m.v 33 = m.v 90 → ¬ m.v 33 ≤ m.v 90 → False := neg_eq_left

theorem c913 (m : Model) : m.v 33 = m.v 90 → ¬ m.v 90 ≤ m.v 33 → False := neg_eq_right

theorem c914 (m : Model) : m.v 33 = m.v 90 → m.v 18 ≤ m.v 69 → False := by
  intro e alt
  rw [perm504 m, perm516 m] at e
  rw [perm204 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c915 (m : Model) : m.v 33 = m.v 90 → m.v 25 ≤ m.v 76 → False := by
  intro e alt
  rw [perm504 m, perm516 m] at e
  rw [perm304 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c916 (m : Model) : m.v 18 = m.v 69 → m.v 25 = m.v 76 → False := by
  intro e e₂
  rw [perm204 m, perm216 m] at e
  rw [perm304 m, perm316 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c918 (m : Model) : m.v 25 = m.v 76 → m.v 33 = m.v 90 → False := by
  intro e e₂
  rw [perm304 m, perm316 m] at e
  rw [perm504 m, perm516 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c919 (m : Model) : m.v 20 = m.v 67 → ¬ m.v 20 ≤ m.v 67 → False := neg_eq_left

theorem c920 (m : Model) : m.v 20 = m.v 67 → ¬ m.v 67 ≤ m.v 20 → False := neg_eq_right

theorem c925 (m : Model) : m.v 27 = m.v 74 → ¬ m.v 27 ≤ m.v 74 → False := neg_eq_left

theorem c931 (m : Model) : m.v 41 = m.v 82 → ¬ m.v 41 ≤ m.v 82 → False := neg_eq_left

theorem c937 (m : Model) : m.v 20 = m.v 67 → m.v 27 = m.v 74 → False := by
  intro e e₂
  rw [perm206 m, perm214 m] at e
  rw [perm306 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c940 (m : Model) : m.v 9 = m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_eq_left

theorem c941 (m : Model) : m.v 9 = m.v 139 → ¬ m.v 139 ≤ m.v 9 → False := neg_eq_right

theorem c942 (m : Model) : m.v 9 = m.v 139 → m.v 188 ≤ m.v 10 → False := by
  intro e alt
  rw [perm201 m, perm256 m] at e
  rw [perm356 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c944 (m : Model) : m.v 10 = m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_eq_left

theorem c945 (m : Model) : m.v 10 = m.v 188 → ¬ m.v 188 ≤ m.v 10 → False := neg_eq_right

theorem c946 (m : Model) : m.v 10 = m.v 188 → m.v 9 ≤ m.v 139 → False := by
  intro e alt
  rw [perm301 m, perm356 m] at e
  rw [perm201 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c947 (m : Model) : m.v 10 = m.v 188 → m.v 237 ≤ m.v 11 → False := by
  intro e alt
  rw [perm301 m, perm356 m] at e
  rw [perm456 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c948 (m : Model) : m.v 11 = m.v 237 → ¬ m.v 11 ≤ m.v 237 → False := neg_eq_left

theorem c949 (m : Model) : m.v 11 = m.v 237 → ¬ m.v 237 ≤ m.v 11 → False := neg_eq_right

theorem c950 (m : Model) : m.v 11 = m.v 237 → m.v 9 ≤ m.v 139 → False := by
  intro e alt
  rw [perm401 m, perm456 m] at e
  rw [perm201 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c951 (m : Model) : m.v 11 = m.v 237 → m.v 10 ≤ m.v 188 → False := by
  intro e alt
  rw [perm401 m, perm456 m] at e
  rw [perm301 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 5)
  · exact alt

theorem c952 (m : Model) : m.v 9 = m.v 139 → m.v 10 = m.v 188 → False := by
  intro e e₂
  rw [perm201 m, perm256 m] at e
  rw [perm301 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c954 (m : Model) : m.v 10 = m.v 188 → m.v 11 = m.v 237 → False := by
  intro e e₂
  rw [perm301 m, perm356 m] at e
  rw [perm401 m, perm456 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c955 (m : Model) : m.v 19 = m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_eq_left

theorem c956 (m : Model) : m.v 19 = m.v 69 → ¬ m.v 69 ≤ m.v 19 → False := neg_eq_right

theorem c957 (m : Model) : m.v 19 = m.v 69 → m.v 76 ≤ m.v 26 → False := by
  intro e alt
  rw [perm205 m, perm216 m] at e
  rw [perm316 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c958 (m : Model) : m.v 19 = m.v 69 → m.v 83 ≤ m.v 33 → False := by
  intro e alt
  rw [perm205 m, perm216 m] at e
  rw [perm416 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c959 (m : Model) : m.v 26 = m.v 76 → ¬ m.v 26 ≤ m.v 76 → False := neg_eq_left

theorem c960 (m : Model) : m.v 26 = m.v 76 → ¬ m.v 76 ≤ m.v 26 → False := neg_eq_right

theorem c961 (m : Model) : m.v 26 = m.v 76 → m.v 19 ≤ m.v 69 → False := by
  intro e alt
  rw [perm305 m, perm316 m] at e
  rw [perm205 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c962 (m : Model) : m.v 26 = m.v 76 → m.v 83 ≤ m.v 33 → False := by
  intro e alt
  rw [perm305 m, perm316 m] at e
  rw [perm416 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c963 (m : Model) : m.v 33 = m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_eq_left

theorem c964 (m : Model) : m.v 33 = m.v 83 → ¬ m.v 83 ≤ m.v 33 → False := neg_eq_right

theorem c965 (m : Model) : m.v 33 = m.v 83 → m.v 19 ≤ m.v 69 → False := by
  intro e alt
  rw [perm405 m, perm416 m] at e
  rw [perm205 m, perm216 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c966 (m : Model) : m.v 33 = m.v 83 → m.v 26 ≤ m.v 76 → False := by
  intro e alt
  rw [perm405 m, perm416 m] at e
  rw [perm305 m, perm316 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c967 (m : Model) : m.v 19 = m.v 69 → m.v 26 = m.v 76 → False := by
  intro e e₂
  rw [perm205 m, perm216 m] at e
  rw [perm305 m, perm316 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c968 (m : Model) : m.v 19 = m.v 69 → m.v 33 = m.v 83 → False := by
  intro e e₂
  rw [perm205 m, perm216 m] at e
  rw [perm405 m, perm416 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 4) (one_anchor (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c969 (m : Model) : m.v 26 = m.v 76 → m.v 33 = m.v 83 → False := by
  intro e e₂
  rw [perm305 m, perm316 m] at e
  rw [perm405 m, perm416 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c970 (m : Model) : m.v 20 = m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_eq_left

theorem c971 (m : Model) : m.v 20 = m.v 68 → ¬ m.v 68 ≤ m.v 20 → False := neg_eq_right

theorem c976 (m : Model) : m.v 27 = m.v 75 → ¬ m.v 27 ≤ m.v 75 → False := neg_eq_left

theorem c977 (m : Model) : m.v 27 = m.v 75 → ¬ m.v 75 ≤ m.v 27 → False := neg_eq_right

theorem c978 (m : Model) : m.v 27 = m.v 75 → m.outer 90 → m.v 68 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm306 m, perm315 m] at e
  rw [perm215 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c981 (m : Model) : m.v 27 = m.v 75 → ¬ m.outer 90 → m.v 82 ≤ m.v 34 → False := by
  intro e p alt
  rw [perm306 m, perm315 m] at e
  rw [perm415 m, perm406 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c982 (m : Model) : m.v 34 = m.v 82 → ¬ m.v 34 ≤ m.v 82 → False := neg_eq_left

theorem c988 (m : Model) : m.v 20 = m.v 68 → m.v 27 = m.v 75 → False := by
  intro e e₂
  rw [perm206 m, perm215 m] at e
  rw [perm306 m, perm315 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c991 (m : Model) : m.v 9 = m.v 74 → ¬ m.v 9 ≤ m.v 74 → False := neg_eq_left

theorem c992 (m : Model) : m.v 9 = m.v 74 → ¬ m.v 74 ≤ m.v 9 → False := neg_eq_right

theorem c993 (m : Model) : m.v 9 = m.v 74 → m.v 180 ≤ m.v 19 → False := by
  intro e alt
  rw [perm102 m, perm134 m] at e
  rw [perm534 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c995 (m : Model) : m.v 19 = m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_eq_left

theorem c996 (m : Model) : m.v 19 = m.v 180 → ¬ m.v 180 ≤ m.v 19 → False := neg_eq_right

theorem c998 (m : Model) : m.v 19 = m.v 180 → m.v 181 ≤ m.v 20 → False := by
  intro e alt
  rw [perm502 m, perm534 m] at e
  rw [perm634 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c999 (m : Model) : m.v 20 = m.v 181 → ¬ m.v 20 ≤ m.v 181 → False := neg_eq_left

theorem c1000 (m : Model) : m.v 20 = m.v 181 → ¬ m.v 181 ≤ m.v 20 → False := neg_eq_right

theorem c1002 (m : Model) : m.v 20 = m.v 181 → m.v 19 ≤ m.v 180 → False := by
  intro e alt
  rw [perm602 m, perm634 m] at e
  rw [perm502 m, perm534 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1005 (m : Model) : m.v 19 = m.v 180 → m.v 20 = m.v 181 → False := by
  intro e e₂
  rw [perm502 m, perm534 m] at e
  rw [perm602 m, perm634 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1006 (m : Model) : m.v 10 = m.v 67 → ¬ m.v 10 ≤ m.v 67 → False := neg_eq_left

theorem c1007 (m : Model) : m.v 10 = m.v 67 → ¬ m.v 67 ≤ m.v 10 → False := neg_eq_right

theorem c1008 (m : Model) : m.v 10 = m.v 67 → m.v 131 ≤ m.v 26 → False := by
  intro e alt
  rw [perm103 m, perm124 m] at e
  rw [perm524 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1010 (m : Model) : m.v 26 = m.v 131 → ¬ m.v 26 ≤ m.v 131 → False := neg_eq_left

theorem c1011 (m : Model) : m.v 26 = m.v 131 → ¬ m.v 131 ≤ m.v 26 → False := neg_eq_right

theorem c1013 (m : Model) : m.v 26 = m.v 131 → m.v 132 ≤ m.v 27 → False := by
  intro e alt
  rw [perm503 m, perm524 m] at e
  rw [perm624 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1014 (m : Model) : m.v 27 = m.v 132 → ¬ m.v 27 ≤ m.v 132 → False := neg_eq_left

theorem c1015 (m : Model) : m.v 27 = m.v 132 → ¬ m.v 132 ≤ m.v 27 → False := neg_eq_right

theorem c1017 (m : Model) : m.v 27 = m.v 132 → m.v 26 ≤ m.v 131 → False := by
  intro e alt
  rw [perm603 m, perm624 m] at e
  rw [perm503 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1020 (m : Model) : m.v 26 = m.v 131 → m.v 27 = m.v 132 → False := by
  intro e e₂
  rw [perm503 m, perm524 m] at e
  rw [perm603 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1021 (m : Model) : m.v 11 = m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_eq_left

theorem c1022 (m : Model) : m.v 11 = m.v 66 → ¬ m.v 66 ≤ m.v 11 → False := neg_eq_right

theorem c1027 (m : Model) : m.v 33 = m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_eq_left

theorem c1028 (m : Model) : m.v 33 = m.v 124 → ¬ m.v 124 ≤ m.v 33 → False := neg_eq_right

theorem c1029 (m : Model) : m.v 33 = m.v 124 → m.outer 123 → m.v 66 ≤ m.v 11 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1032 (m : Model) : m.v 33 = m.v 124 → ¬ m.outer 123 → m.v 125 ≤ m.v 34 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm623 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1033 (m : Model) : m.v 34 = m.v 125 → ¬ m.v 34 ≤ m.v 125 → False := neg_eq_left

theorem c1034 (m : Model) : m.v 34 = m.v 125 → ¬ m.v 125 ≤ m.v 34 → False := neg_eq_right

theorem c1035 (m : Model) : m.v 34 = m.v 125 → m.outer 123 → m.v 66 ≤ m.v 11 → False := by
  intro e p alt
  rw [perm604 m, perm623 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1038 (m : Model) : m.v 34 = m.v 125 → ¬ m.outer 123 → m.v 33 ≤ m.v 124 → False := by
  intro e p alt
  rw [perm604 m, perm623 m] at e
  rw [perm504 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1041 (m : Model) : m.v 33 = m.v 124 → m.v 34 = m.v 125 → False := by
  intro e e₂
  rw [perm504 m, perm523 m] at e
  rw [perm604 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1042 (m : Model) : m.v 9 = m.v 75 → ¬ m.v 9 ≤ m.v 75 → False := neg_eq_left

theorem c1043 (m : Model) : m.v 9 = m.v 75 → ¬ m.v 75 ≤ m.v 9 → False := neg_eq_right

theorem c1044 (m : Model) : m.v 9 = m.v 75 → m.v 180 ≤ m.v 18 → False := by
  intro e alt
  rw [perm102 m, perm135 m] at e
  rw [perm435 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1045 (m : Model) : m.v 9 = m.v 75 → m.v 188 ≤ m.v 20 → False := by
  intro e alt
  rw [perm102 m, perm135 m] at e
  rw [perm635 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1046 (m : Model) : m.v 18 = m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_eq_left

theorem c1047 (m : Model) : m.v 18 = m.v 180 → ¬ m.v 180 ≤ m.v 18 → False := neg_eq_right

theorem c1048 (m : Model) : m.v 18 = m.v 180 → m.v 9 ≤ m.v 75 → False := by
  intro e alt
  rw [perm402 m, perm435 m] at e
  rw [perm102 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1049 (m : Model) : m.v 18 = m.v 180 → m.v 188 ≤ m.v 20 → False := by
  intro e alt
  rw [perm402 m, perm435 m] at e
  rw [perm635 m, perm602 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1050 (m : Model) : m.v 20 = m.v 188 → ¬ m.v 20 ≤ m.v 188 → False := neg_eq_left

theorem c1051 (m : Model) : m.v 20 = m.v 188 → ¬ m.v 188 ≤ m.v 20 → False := neg_eq_right

theorem c1053 (m : Model) : m.v 20 = m.v 188 → m.v 18 ≤ m.v 180 → False := by
  intro e alt
  rw [perm602 m, perm635 m] at e
  rw [perm402 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1054 (m : Model) : m.v 9 = m.v 75 → m.v 18 = m.v 180 → False := by
  intro e e₂
  rw [perm102 m, perm135 m] at e
  rw [perm402 m, perm435 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1056 (m : Model) : m.v 18 = m.v 180 → m.v 20 = m.v 188 → False := by
  intro e e₂
  rw [perm402 m, perm435 m] at e
  rw [perm602 m, perm635 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1057 (m : Model) : m.v 10 = m.v 68 → ¬ m.v 10 ≤ m.v 68 → False := neg_eq_left

theorem c1058 (m : Model) : m.v 10 = m.v 68 → ¬ m.v 68 ≤ m.v 10 → False := neg_eq_right

theorem c1059 (m : Model) : m.v 10 = m.v 68 → m.v 131 ≤ m.v 25 → False := by
  intro e alt
  rw [perm103 m, perm125 m] at e
  rw [perm425 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1061 (m : Model) : m.v 25 = m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_eq_left

theorem c1062 (m : Model) : m.v 25 = m.v 131 → ¬ m.v 131 ≤ m.v 25 → False := neg_eq_right

theorem c1064 (m : Model) : m.v 25 = m.v 131 → m.v 139 ≤ m.v 27 → False := by
  intro e alt
  rw [perm403 m, perm425 m] at e
  rw [perm625 m, perm603 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1065 (m : Model) : m.v 27 = m.v 139 → ¬ m.v 27 ≤ m.v 139 → False := neg_eq_left

theorem c1066 (m : Model) : m.v 27 = m.v 139 → ¬ m.v 139 ≤ m.v 27 → False := neg_eq_right

theorem c1068 (m : Model) : m.v 27 = m.v 139 → m.v 25 ≤ m.v 131 → False := by
  intro e alt
  rw [perm603 m, perm625 m] at e
  rw [perm403 m, perm425 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1069 (m : Model) : m.v 10 = m.v 68 → m.v 25 = m.v 131 → False := by
  intro e e₂
  rw [perm103 m, perm125 m] at e
  rw [perm403 m, perm425 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1072 (m : Model) : m.v 12 = m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_eq_left

theorem c1073 (m : Model) : m.v 12 = m.v 66 → ¬ m.v 66 ≤ m.v 12 → False := neg_eq_right

theorem c1074 (m : Model) : m.v 12 = m.v 66 → m.outer 124 → m.v 33 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1077 (m : Model) : m.v 12 = m.v 66 → ¬ m.outer 124 → m.v 125 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm623 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1078 (m : Model) : m.v 33 = m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_eq_left

theorem c1079 (m : Model) : m.v 33 = m.v 123 → ¬ m.v 123 ≤ m.v 33 → False := neg_eq_right

theorem c1080 (m : Model) : m.v 33 = m.v 123 → m.outer 124 → m.v 66 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1083 (m : Model) : m.v 33 = m.v 123 → ¬ m.outer 124 → m.v 125 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm405 m, perm423 m] at e
  rw [perm623 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1084 (m : Model) : m.v 41 = m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_eq_left

theorem c1085 (m : Model) : m.v 41 = m.v 125 → ¬ m.v 125 ≤ m.v 41 → False := neg_eq_right

theorem c1086 (m : Model) : m.v 41 = m.v 125 → m.outer 124 → m.v 66 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm605 m, perm623 m] at e
  rw [perm123 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1089 (m : Model) : m.v 41 = m.v 125 → ¬ m.outer 124 → m.v 33 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm605 m, perm623 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1090 (m : Model) : m.v 12 = m.v 66 → m.v 33 = m.v 123 → False := by
  intro e e₂
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1091 (m : Model) : m.v 12 = m.v 66 → m.v 41 = m.v 125 → False := by
  intro e e₂
  rw [perm105 m, perm123 m] at e
  rw [perm605 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1092 (m : Model) : m.v 33 = m.v 123 → m.v 41 = m.v 125 → False := by
  intro e e₂
  rw [perm405 m, perm423 m] at e
  rw [perm605 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1093 (m : Model) : m.v 9 = m.v 76 → ¬ m.v 9 ≤ m.v 76 → False := neg_eq_left

theorem c1094 (m : Model) : m.v 9 = m.v 76 → ¬ m.v 76 ≤ m.v 9 → False := neg_eq_right

theorem c1097 (m : Model) : m.v 18 = m.v 181 → ¬ m.v 18 ≤ m.v 181 → False := neg_eq_left

theorem c1098 (m : Model) : m.v 18 = m.v 181 → ¬ m.v 181 ≤ m.v 18 → False := neg_eq_right

theorem c1100 (m : Model) : m.v 18 = m.v 181 → m.v 188 ≤ m.v 19 → False := by
  intro e alt
  rw [perm402 m, perm436 m] at e
  rw [perm536 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1101 (m : Model) : m.v 19 = m.v 188 → ¬ m.v 19 ≤ m.v 188 → False := neg_eq_left

theorem c1102 (m : Model) : m.v 19 = m.v 188 → ¬ m.v 188 ≤ m.v 19 → False := neg_eq_right

theorem c1104 (m : Model) : m.v 19 = m.v 188 → m.v 18 ≤ m.v 181 → False := by
  intro e alt
  rw [perm502 m, perm536 m] at e
  rw [perm402 m, perm436 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1107 (m : Model) : m.v 18 = m.v 181 → m.v 19 = m.v 188 → False := by
  intro e e₂
  rw [perm402 m, perm436 m] at e
  rw [perm502 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1108 (m : Model) : m.v 10 = m.v 69 → ¬ m.v 10 ≤ m.v 69 → False := neg_eq_left

theorem c1109 (m : Model) : m.v 10 = m.v 69 → ¬ m.v 69 ≤ m.v 10 → False := neg_eq_right

theorem c1111 (m : Model) : m.v 10 = m.v 69 → m.v 139 ≤ m.v 26 → False := by
  intro e alt
  rw [perm103 m, perm126 m] at e
  rw [perm526 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1112 (m : Model) : m.v 25 = m.v 132 → ¬ m.v 25 ≤ m.v 132 → False := neg_eq_left

theorem c1113 (m : Model) : m.v 25 = m.v 132 → ¬ m.v 132 ≤ m.v 25 → False := neg_eq_right

theorem c1114 (m : Model) : m.v 25 = m.v 132 → m.v 10 ≤ m.v 69 → False := by
  intro e alt
  rw [perm403 m, perm426 m] at e
  rw [perm103 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1115 (m : Model) : m.v 25 = m.v 132 → m.v 139 ≤ m.v 26 → False := by
  intro e alt
  rw [perm403 m, perm426 m] at e
  rw [perm526 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1116 (m : Model) : m.v 26 = m.v 139 → ¬ m.v 26 ≤ m.v 139 → False := neg_eq_left

theorem c1117 (m : Model) : m.v 26 = m.v 139 → ¬ m.v 139 ≤ m.v 26 → False := neg_eq_right

theorem c1119 (m : Model) : m.v 26 = m.v 139 → m.v 25 ≤ m.v 132 → False := by
  intro e alt
  rw [perm503 m, perm526 m] at e
  rw [perm403 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1123 (m : Model) : m.v 13 = m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_eq_left

theorem c1124 (m : Model) : m.v 13 = m.v 66 → ¬ m.v 66 ≤ m.v 13 → False := neg_eq_right

theorem c1125 (m : Model) : m.v 13 = m.v 66 → m.outer 125 → m.v 34 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1128 (m : Model) : m.v 13 = m.v 66 → ¬ m.outer 125 → m.v 124 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm106 m, perm123 m] at e
  rw [perm523 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1129 (m : Model) : m.v 34 = m.v 123 → ¬ m.v 34 ≤ m.v 123 → False := neg_eq_left

theorem c1131 (m : Model) : m.v 34 = m.v 123 → m.outer 125 → m.v 66 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm406 m, perm423 m] at e
  rw [perm123 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1134 (m : Model) : m.v 34 = m.v 123 → ¬ m.outer 125 → m.v 124 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm406 m, perm423 m] at e
  rw [perm523 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1135 (m : Model) : m.v 41 = m.v 124 → ¬ m.v 41 ≤ m.v 124 → False := neg_eq_left

theorem c1136 (m : Model) : m.v 41 = m.v 124 → ¬ m.v 124 ≤ m.v 41 → False := neg_eq_right

theorem c1141 (m : Model) : m.v 13 = m.v 66 → m.v 34 = m.v 123 → False := by
  intro e e₂
  rw [perm106 m, perm123 m] at e
  rw [perm406 m, perm423 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1142 (m : Model) : m.v 13 = m.v 66 → m.v 41 = m.v 124 → False := by
  intro e e₂
  rw [perm106 m, perm123 m] at e
  rw [perm506 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1144 (m : Model) : m.v 9 = m.v 82 → ¬ m.v 9 ≤ m.v 82 → False := neg_eq_left

theorem c1146 (m : Model) : m.v 9 = m.v 82 → m.v 180 ≤ m.v 17 → False := by
  intro e alt
  rw [perm102 m, perm145 m] at e
  rw [perm345 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1148 (m : Model) : m.v 17 = m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_eq_left

theorem c1149 (m : Model) : m.v 17 = m.v 180 → ¬ m.v 180 ≤ m.v 17 → False := neg_eq_right

theorem c1152 (m : Model) : m.v 20 = m.v 237 → ¬ m.v 20 ≤ m.v 237 → False := neg_eq_left

theorem c1153 (m : Model) : m.v 20 = m.v 237 → ¬ m.v 237 ≤ m.v 20 → False := neg_eq_right

theorem c1155 (m : Model) : m.v 20 = m.v 237 → m.v 17 ≤ m.v 180 → False := by
  intro e alt
  rw [perm602 m, perm645 m] at e
  rw [perm302 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1159 (m : Model) : m.v 11 = m.v 68 → ¬ m.v 11 ≤ m.v 68 → False := neg_eq_left

theorem c1161 (m : Model) : m.v 11 = m.v 68 → m.v 124 ≤ m.v 25 → False := by
  intro e alt
  rw [perm104 m, perm125 m] at e
  rw [perm325 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1163 (m : Model) : m.v 25 = m.v 124 → ¬ m.v 25 ≤ m.v 124 → False := neg_eq_left

theorem c1164 (m : Model) : m.v 25 = m.v 124 → ¬ m.v 124 ≤ m.v 25 → False := neg_eq_right

theorem c1166 (m : Model) : m.v 25 = m.v 124 → m.v 139 ≤ m.v 34 → False := by
  intro e alt
  rw [perm304 m, perm325 m] at e
  rw [perm625 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1167 (m : Model) : m.v 34 = m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_eq_left

theorem c1168 (m : Model) : m.v 34 = m.v 139 → ¬ m.v 139 ≤ m.v 34 → False := neg_eq_right

theorem c1170 (m : Model) : m.v 34 = m.v 139 → m.v 25 ≤ m.v 124 → False := by
  intro e alt
  rw [perm604 m, perm625 m] at e
  rw [perm304 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1174 (m : Model) : m.v 12 = m.v 67 → ¬ m.v 12 ≤ m.v 67 → False := neg_eq_left

theorem c1175 (m : Model) : m.v 12 = m.v 67 → ¬ m.v 67 ≤ m.v 12 → False := neg_eq_right

theorem c1180 (m : Model) : m.v 26 = m.v 123 → ¬ m.v 26 ≤ m.v 123 → False := neg_eq_left

theorem c1181 (m : Model) : m.v 26 = m.v 123 → ¬ m.v 123 ≤ m.v 26 → False := neg_eq_right

theorem c1182 (m : Model) : m.v 26 = m.v 123 → m.outer 131 → m.v 67 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1185 (m : Model) : m.v 26 = m.v 123 → ¬ m.outer 131 → m.v 132 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm305 m, perm324 m] at e
  rw [perm624 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1186 (m : Model) : m.v 41 = m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_eq_left

theorem c1187 (m : Model) : m.v 41 = m.v 132 → ¬ m.v 132 ≤ m.v 41 → False := neg_eq_right

theorem c1188 (m : Model) : m.v 41 = m.v 132 → m.outer 131 → m.v 67 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm605 m, perm624 m] at e
  rw [perm124 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1191 (m : Model) : m.v 41 = m.v 132 → ¬ m.outer 131 → m.v 26 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm605 m, perm624 m] at e
  rw [perm305 m, perm324 m] at alt
  apply strict_cross (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1192 (m : Model) : m.v 12 = m.v 67 → m.v 26 = m.v 123 → False := by
  intro e e₂
  rw [perm105 m, perm124 m] at e
  rw [perm305 m, perm324 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1193 (m : Model) : m.v 12 = m.v 67 → m.v 41 = m.v 132 → False := by
  intro e e₂
  rw [perm105 m, perm124 m] at e
  rw [perm605 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 6) (one_anchor (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1195 (m : Model) : m.v 9 = m.v 83 → ¬ m.v 9 ≤ m.v 83 → False := neg_eq_left

theorem c1196 (m : Model) : m.v 9 = m.v 83 → ¬ m.v 83 ≤ m.v 9 → False := neg_eq_right

theorem c1197 (m : Model) : m.v 9 = m.v 83 → m.v 181 ≤ m.v 17 → False := by
  intro e alt
  rw [perm102 m, perm146 m] at e
  rw [perm346 m, perm302 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1199 (m : Model) : m.v 17 = m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_eq_left

theorem c1200 (m : Model) : m.v 17 = m.v 181 → ¬ m.v 181 ≤ m.v 17 → False := neg_eq_right

theorem c1202 (m : Model) : m.v 17 = m.v 181 → m.v 237 ≤ m.v 19 → False := by
  intro e alt
  rw [perm302 m, perm346 m] at e
  rw [perm546 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1203 (m : Model) : m.v 19 = m.v 237 → ¬ m.v 19 ≤ m.v 237 → False := neg_eq_left

theorem c1204 (m : Model) : m.v 19 = m.v 237 → ¬ m.v 237 ≤ m.v 19 → False := neg_eq_right

theorem c1206 (m : Model) : m.v 19 = m.v 237 → m.v 17 ≤ m.v 181 → False := by
  intro e alt
  rw [perm502 m, perm546 m] at e
  rw [perm302 m, perm346 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1210 (m : Model) : m.v 11 = m.v 69 → ¬ m.v 11 ≤ m.v 69 → False := neg_eq_left

theorem c1211 (m : Model) : m.v 11 = m.v 69 → ¬ m.v 69 ≤ m.v 11 → False := neg_eq_right

theorem c1212 (m : Model) : m.v 11 = m.v 69 → m.v 125 ≤ m.v 25 → False := by
  intro e alt
  rw [perm104 m, perm126 m] at e
  rw [perm326 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1214 (m : Model) : m.v 25 = m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_eq_left

theorem c1215 (m : Model) : m.v 25 = m.v 125 → ¬ m.v 125 ≤ m.v 25 → False := neg_eq_right

theorem c1217 (m : Model) : m.v 25 = m.v 125 → m.v 139 ≤ m.v 33 → False := by
  intro e alt
  rw [perm304 m, perm326 m] at e
  rw [perm526 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1218 (m : Model) : m.v 33 = m.v 139 → ¬ m.v 33 ≤ m.v 139 → False := neg_eq_left

theorem c1219 (m : Model) : m.v 33 = m.v 139 → ¬ m.v 139 ≤ m.v 33 → False := neg_eq_right

theorem c1221 (m : Model) : m.v 33 = m.v 139 → m.v 25 ≤ m.v 125 → False := by
  intro e alt
  rw [perm504 m, perm526 m] at e
  rw [perm304 m, perm326 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1225 (m : Model) : m.v 13 = m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_eq_left

theorem c1226 (m : Model) : m.v 13 = m.v 67 → ¬ m.v 67 ≤ m.v 13 → False := neg_eq_right

theorem c1231 (m : Model) : m.v 27 = m.v 123 → ¬ m.v 27 ≤ m.v 123 → False := neg_eq_left

theorem c1233 (m : Model) : m.v 27 = m.v 123 → m.outer 132 → m.v 67 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm306 m, perm324 m] at e
  rw [perm124 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1236 (m : Model) : m.v 27 = m.v 123 → ¬ m.outer 132 → m.v 131 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm306 m, perm324 m] at e
  rw [perm524 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1237 (m : Model) : m.v 41 = m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_eq_left

theorem c1238 (m : Model) : m.v 41 = m.v 131 → ¬ m.v 131 ≤ m.v 41 → False := neg_eq_right

theorem c1245 (m : Model) : m.v 27 = m.v 123 → m.v 41 = m.v 131 → False := by
  intro e e₂
  rw [perm306 m, perm324 m] at e
  rw [perm506 m, perm524 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1246 (m : Model) : m.v 9 = m.v 90 → ¬ m.v 9 ≤ m.v 90 → False := neg_eq_left

theorem c1247 (m : Model) : m.v 9 = m.v 90 → ¬ m.v 90 ≤ m.v 9 → False := neg_eq_right

theorem c1250 (m : Model) : m.v 17 = m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_eq_left

theorem c1251 (m : Model) : m.v 17 = m.v 188 → ¬ m.v 188 ≤ m.v 17 → False := neg_eq_right

theorem c1252 (m : Model) : m.v 17 = m.v 188 → m.v 9 ≤ m.v 90 → False := by
  intro e alt
  rw [perm302 m, perm356 m] at e
  rw [perm102 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c1253 (m : Model) : m.v 17 = m.v 188 → m.v 237 ≤ m.v 18 → False := by
  intro e alt
  rw [perm302 m, perm356 m] at e
  rw [perm456 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c1254 (m : Model) : m.v 18 = m.v 237 → ¬ m.v 18 ≤ m.v 237 → False := neg_eq_left

theorem c1255 (m : Model) : m.v 18 = m.v 237 → ¬ m.v 237 ≤ m.v 18 → False := neg_eq_right

theorem c1257 (m : Model) : m.v 18 = m.v 237 → m.v 17 ≤ m.v 188 → False := by
  intro e alt
  rw [perm402 m, perm456 m] at e
  rw [perm302 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 5)
  · exact alt

theorem c1258 (m : Model) : m.v 9 = m.v 90 → m.v 17 = m.v 188 → False := by
  intro e e₂
  rw [perm102 m, perm156 m] at e
  rw [perm302 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1260 (m : Model) : m.v 17 = m.v 188 → m.v 18 = m.v 237 → False := by
  intro e e₂
  rw [perm302 m, perm356 m] at e
  rw [perm402 m, perm456 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1261 (m : Model) : m.v 12 = m.v 69 → ¬ m.v 12 ≤ m.v 69 → False := neg_eq_left

theorem c1262 (m : Model) : m.v 12 = m.v 69 → ¬ m.v 69 ≤ m.v 12 → False := neg_eq_right

theorem c1263 (m : Model) : m.v 12 = m.v 69 → m.v 125 ≤ m.v 26 → False := by
  intro e alt
  rw [perm105 m, perm126 m] at e
  rw [perm326 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1264 (m : Model) : m.v 12 = m.v 69 → m.v 132 ≤ m.v 33 → False := by
  intro e alt
  rw [perm105 m, perm126 m] at e
  rw [perm426 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt


end RectangularCircumradii.Signed.SevenMix
