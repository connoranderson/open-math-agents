import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c7165 (m : Model) : m.v 95 = m.v 110 → m.outer 1911 → m.v 159 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm137 m, perm156 m] at e
  rw [perm237 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7166 (m : Model) : m.v 95 = m.v 110 → ¬ m.outer 1911 → m.v 174 ≤ m.v 159 → False := by
  intro e p alt
  rw [perm137 m, perm156 m] at e
  rw [perm256 m, perm237 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7168 (m : Model) : m.v 95 = m.v 110 → ¬ m.outer 1911 → m.v 302 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm137 m, perm156 m] at e
  rw [perm456 m, perm437 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7185 (m : Model) : m.v 31 = m.v 46 → m.v 95 = m.v 110 → False := by
  intro e e₂
  rw [perm037 m, perm056 m] at e
  rw [perm137 m, perm156 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7198 (m : Model) : m.v 101 = m.v 119 → m.v 37 ≤ m.v 55 → False := by
  intro e alt
  rw [perm145 m, perm167 m] at e
  rw [perm045 m, perm067 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c7204 (m : Model) : m.v 165 = m.v 183 → m.v 101 ≤ m.v 119 → False := by
  intro e alt
  rw [perm245 m, perm267 m] at e
  rw [perm145 m, perm167 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c7210 (m : Model) : m.v 229 = m.v 247 → m.v 165 ≤ m.v 183 → False := by
  intro e alt
  rw [perm345 m, perm367 m] at e
  rw [perm245 m, perm267 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 6)
  · exact alt

theorem c7224 (m : Model) : m.v 102 = m.v 111 → m.v 38 ≤ m.v 47 → False := by
  intro e alt
  rw [perm146 m, perm157 m] at e
  rw [perm046 m, perm057 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c7230 (m : Model) : m.v 166 = m.v 175 → m.v 102 ≤ m.v 111 → False := by
  intro e alt
  rw [perm246 m, perm257 m] at e
  rw [perm146 m, perm157 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c7236 (m : Model) : m.v 230 = m.v 239 → m.v 166 ≤ m.v 175 → False := by
  intro e alt
  rw [perm346 m, perm357 m] at e
  rw [perm246 m, perm257 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 7) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 6) (m.hp 5)
  · exact alt

theorem c7242 (m : Model) : m.v 166 = m.v 175 → m.v 230 = m.v 239 → False := by
  intro e e₂
  rw [perm246 m, perm257 m] at e
  rw [perm346 m, perm357 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 6) (m.hp 5) (m.hp 7) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7246 (m : Model) : m.v 39 = m.v 46 → ¬ m.outer 2423 → m.v 110 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm047 m, perm056 m] at e
  rw [perm156 m, perm147 m] at alt
  apply strict_cross (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7247 (m : Model) : m.v 39 = m.v 46 → m.outer 2423 → m.v 167 ≤ m.v 174 → False := by
  intro e p alt
  rw [perm047 m, perm056 m] at e
  rw [perm247 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 2))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7249 (m : Model) : m.v 39 = m.v 46 → m.outer 2423 → m.v 231 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm047 m, perm056 m] at e
  rw [perm347 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7250 (m : Model) : m.v 39 = m.v 46 → ¬ m.outer 2423 → m.v 238 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm047 m, perm056 m] at e
  rw [perm356 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7253 (m : Model) : m.v 103 = m.v 110 → m.outer 2423 → m.v 46 ≤ m.v 39 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm056 m, perm047 m] at alt
  apply strict_cross (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 8) < 1))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7256 (m : Model) : m.v 103 = m.v 110 → ¬ m.outer 2423 → m.v 174 ≤ m.v 167 → False := by
  intro e p alt
  rw [perm147 m, perm156 m] at e
  rw [perm256 m, perm247 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 8) < 2))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7265 (m : Model) : m.v 167 = m.v 174 → m.outer 2423 → m.v 231 ≤ m.v 238 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm347 m, perm356 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7266 (m : Model) : m.v 167 = m.v 174 → ¬ m.outer 2423 → m.v 238 ≤ m.v 231 → False := by
  intro e p alt
  rw [perm247 m, perm256 m] at e
  rw [perm356 m, perm347 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 4) (m.hp 7) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 8) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7275 (m : Model) : m.v 39 = m.v 46 → m.v 103 = m.v 110 → False := by
  intro e e₂
  rw [perm047 m, perm056 m] at e
  rw [perm147 m, perm156 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 1) (one_anchor (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7276 (m : Model) : m.v 39 = m.v 46 → m.v 167 = m.v 174 → False := by
  intro e e₂
  rw [perm047 m, perm056 m] at e
  rw [perm247 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 2) (one_anchor (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7277 (m : Model) : m.v 39 = m.v 46 → m.v 231 = m.v 238 → False := by
  intro e e₂
  rw [perm047 m, perm056 m] at e
  rw [perm347 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 8) ≠ 3) (one_anchor (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7278 (m : Model) : m.v 103 = m.v 110 → m.v 167 = m.v 174 → False := by
  intro e e₂
  rw [perm147 m, perm156 m] at e
  rw [perm247 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 8) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7280 (m : Model) : m.v 167 = m.v 174 → m.v 231 = m.v 238 → False := by
  intro e e₂
  rw [perm247 m, perm256 m] at e
  rw [perm347 m, perm356 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 8) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7281 (m : Model) : ¬ m.v 12 = m.v 156 → ¬ m.v 20 = m.v 92 → ¬ m.v 28 = m.v 84 → ¬ m.v 11 = m.v 156 → ¬ m.v 19 = m.v 92 → ¬ m.v 28 = m.v 83 → ¬ m.v 10 = m.v 156 → ¬ m.v 19 = m.v 84 → ¬ m.v 20 = m.v 83 → ¬ m.v 10 = m.v 92 → ¬ m.v 11 = m.v 84 → ¬ m.v 12 = m.v 83 → ¬ m.v 10 = m.v 28 → ¬ m.v 11 = m.v 20 → ¬ m.v 12 = m.v 19 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 4]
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

theorem c7282 (m : Model) : ¬ m.v 13 = m.v 157 → ¬ m.v 21 = m.v 93 → ¬ m.v 29 = m.v 85 → ¬ m.v 11 = m.v 157 → ¬ m.v 19 = m.v 93 → ¬ m.v 29 = m.v 83 → ¬ m.v 10 = m.v 157 → ¬ m.v 19 = m.v 85 → ¬ m.v 21 = m.v 83 → ¬ m.v 10 = m.v 93 → ¬ m.v 11 = m.v 85 → ¬ m.v 13 = m.v 83 → ¬ m.v 10 = m.v 29 → ¬ m.v 11 = m.v 21 → ¬ m.v 13 = m.v 19 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 5]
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

theorem c7283 (m : Model) : ¬ m.v 14 = m.v 158 → ¬ m.v 22 = m.v 94 → ¬ m.v 30 = m.v 86 → ¬ m.v 11 = m.v 158 → ¬ m.v 19 = m.v 94 → ¬ m.v 30 = m.v 83 → ¬ m.v 10 = m.v 158 → ¬ m.v 19 = m.v 86 → ¬ m.v 22 = m.v 83 → ¬ m.v 10 = m.v 94 → ¬ m.v 11 = m.v 86 → ¬ m.v 14 = m.v 83 → ¬ m.v 10 = m.v 30 → ¬ m.v 11 = m.v 22 → ¬ m.v 14 = m.v 19 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 6]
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

theorem c7284 (m : Model) : ¬ m.v 15 = m.v 159 → ¬ m.v 23 = m.v 95 → ¬ m.v 31 = m.v 87 → ¬ m.v 11 = m.v 159 → ¬ m.v 19 = m.v 95 → ¬ m.v 31 = m.v 83 → ¬ m.v 10 = m.v 159 → ¬ m.v 19 = m.v 87 → ¬ m.v 23 = m.v 83 → ¬ m.v 10 = m.v 95 → ¬ m.v 11 = m.v 87 → ¬ m.v 15 = m.v 83 → ¬ m.v 10 = m.v 31 → ¬ m.v 11 = m.v 23 → ¬ m.v 15 = m.v 19 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 3, 7]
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

theorem c7285 (m : Model) : ¬ m.v 13 = m.v 165 → ¬ m.v 21 = m.v 101 → ¬ m.v 37 = m.v 85 → ¬ m.v 12 = m.v 165 → ¬ m.v 20 = m.v 101 → ¬ m.v 37 = m.v 84 → ¬ m.v 10 = m.v 165 → ¬ m.v 20 = m.v 85 → ¬ m.v 21 = m.v 84 → ¬ m.v 10 = m.v 101 → ¬ m.v 12 = m.v 85 → ¬ m.v 13 = m.v 84 → ¬ m.v 10 = m.v 37 → ¬ m.v 12 = m.v 21 → ¬ m.v 13 = m.v 20 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 4, 5]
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

theorem c7286 (m : Model) : ¬ m.v 14 = m.v 166 → ¬ m.v 22 = m.v 102 → ¬ m.v 38 = m.v 86 → ¬ m.v 12 = m.v 166 → ¬ m.v 20 = m.v 102 → ¬ m.v 38 = m.v 84 → ¬ m.v 10 = m.v 166 → ¬ m.v 20 = m.v 86 → ¬ m.v 22 = m.v 84 → ¬ m.v 10 = m.v 102 → ¬ m.v 12 = m.v 86 → ¬ m.v 14 = m.v 84 → ¬ m.v 10 = m.v 38 → ¬ m.v 12 = m.v 22 → ¬ m.v 14 = m.v 20 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 4, 6]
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

theorem c7287 (m : Model) : ¬ m.v 15 = m.v 167 → ¬ m.v 23 = m.v 103 → ¬ m.v 39 = m.v 87 → ¬ m.v 12 = m.v 167 → ¬ m.v 20 = m.v 103 → ¬ m.v 39 = m.v 84 → ¬ m.v 10 = m.v 167 → ¬ m.v 20 = m.v 87 → ¬ m.v 23 = m.v 84 → ¬ m.v 10 = m.v 103 → ¬ m.v 12 = m.v 87 → ¬ m.v 15 = m.v 84 → ¬ m.v 10 = m.v 39 → ¬ m.v 12 = m.v 23 → ¬ m.v 15 = m.v 20 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 4, 7]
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

theorem c7288 (m : Model) : ¬ m.v 14 = m.v 174 → ¬ m.v 22 = m.v 110 → ¬ m.v 46 = m.v 86 → ¬ m.v 13 = m.v 174 → ¬ m.v 21 = m.v 110 → ¬ m.v 46 = m.v 85 → ¬ m.v 10 = m.v 174 → ¬ m.v 21 = m.v 86 → ¬ m.v 22 = m.v 85 → ¬ m.v 10 = m.v 110 → ¬ m.v 13 = m.v 86 → ¬ m.v 14 = m.v 85 → ¬ m.v 10 = m.v 46 → ¬ m.v 13 = m.v 22 → ¬ m.v 14 = m.v 21 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 5, 6]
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

theorem c7289 (m : Model) : ¬ m.v 15 = m.v 175 → ¬ m.v 23 = m.v 111 → ¬ m.v 47 = m.v 87 → ¬ m.v 13 = m.v 175 → ¬ m.v 21 = m.v 111 → ¬ m.v 47 = m.v 85 → ¬ m.v 10 = m.v 175 → ¬ m.v 21 = m.v 87 → ¬ m.v 23 = m.v 85 → ¬ m.v 10 = m.v 111 → ¬ m.v 13 = m.v 87 → ¬ m.v 15 = m.v 85 → ¬ m.v 10 = m.v 47 → ¬ m.v 13 = m.v 23 → ¬ m.v 15 = m.v 21 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 5, 7]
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

theorem c7290 (m : Model) : ¬ m.v 15 = m.v 183 → ¬ m.v 23 = m.v 119 → ¬ m.v 55 = m.v 87 → ¬ m.v 14 = m.v 183 → ¬ m.v 22 = m.v 119 → ¬ m.v 55 = m.v 86 → ¬ m.v 10 = m.v 183 → ¬ m.v 22 = m.v 87 → ¬ m.v 23 = m.v 86 → ¬ m.v 10 = m.v 119 → ¬ m.v 14 = m.v 87 → ¬ m.v 15 = m.v 86 → ¬ m.v 10 = m.v 55 → ¬ m.v 14 = m.v 23 → ¬ m.v 15 = m.v 22 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 2, 6, 7]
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

theorem c7291 (m : Model) : ¬ m.v 13 = m.v 229 → ¬ m.v 29 = m.v 101 → ¬ m.v 37 = m.v 93 → ¬ m.v 12 = m.v 229 → ¬ m.v 28 = m.v 101 → ¬ m.v 37 = m.v 92 → ¬ m.v 11 = m.v 229 → ¬ m.v 28 = m.v 93 → ¬ m.v 29 = m.v 92 → ¬ m.v 11 = m.v 101 → ¬ m.v 12 = m.v 93 → ¬ m.v 13 = m.v 92 → ¬ m.v 11 = m.v 37 → ¬ m.v 12 = m.v 29 → ¬ m.v 13 = m.v 28 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 4, 5]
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

theorem c7292 (m : Model) : ¬ m.v 14 = m.v 230 → ¬ m.v 30 = m.v 102 → ¬ m.v 38 = m.v 94 → ¬ m.v 12 = m.v 230 → ¬ m.v 28 = m.v 102 → ¬ m.v 38 = m.v 92 → ¬ m.v 11 = m.v 230 → ¬ m.v 28 = m.v 94 → ¬ m.v 30 = m.v 92 → ¬ m.v 11 = m.v 102 → ¬ m.v 12 = m.v 94 → ¬ m.v 14 = m.v 92 → ¬ m.v 11 = m.v 38 → ¬ m.v 12 = m.v 30 → ¬ m.v 14 = m.v 28 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 4, 6]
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

theorem c7293 (m : Model) : ¬ m.v 15 = m.v 231 → ¬ m.v 31 = m.v 103 → ¬ m.v 39 = m.v 95 → ¬ m.v 12 = m.v 231 → ¬ m.v 28 = m.v 103 → ¬ m.v 39 = m.v 92 → ¬ m.v 11 = m.v 231 → ¬ m.v 28 = m.v 95 → ¬ m.v 31 = m.v 92 → ¬ m.v 11 = m.v 103 → ¬ m.v 12 = m.v 95 → ¬ m.v 15 = m.v 92 → ¬ m.v 11 = m.v 39 → ¬ m.v 12 = m.v 31 → ¬ m.v 15 = m.v 28 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 4, 7]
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

theorem c7294 (m : Model) : ¬ m.v 14 = m.v 238 → ¬ m.v 30 = m.v 110 → ¬ m.v 46 = m.v 94 → ¬ m.v 13 = m.v 238 → ¬ m.v 29 = m.v 110 → ¬ m.v 46 = m.v 93 → ¬ m.v 11 = m.v 238 → ¬ m.v 29 = m.v 94 → ¬ m.v 30 = m.v 93 → ¬ m.v 11 = m.v 110 → ¬ m.v 13 = m.v 94 → ¬ m.v 14 = m.v 93 → ¬ m.v 11 = m.v 46 → ¬ m.v 13 = m.v 30 → ¬ m.v 14 = m.v 29 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 5, 6]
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

theorem c7295 (m : Model) : ¬ m.v 15 = m.v 239 → ¬ m.v 31 = m.v 111 → ¬ m.v 47 = m.v 95 → ¬ m.v 13 = m.v 239 → ¬ m.v 29 = m.v 111 → ¬ m.v 47 = m.v 93 → ¬ m.v 11 = m.v 239 → ¬ m.v 29 = m.v 95 → ¬ m.v 31 = m.v 93 → ¬ m.v 11 = m.v 111 → ¬ m.v 13 = m.v 95 → ¬ m.v 15 = m.v 93 → ¬ m.v 11 = m.v 47 → ¬ m.v 13 = m.v 31 → ¬ m.v 15 = m.v 29 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 5, 7]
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

theorem c7296 (m : Model) : ¬ m.v 15 = m.v 247 → ¬ m.v 31 = m.v 119 → ¬ m.v 55 = m.v 95 → ¬ m.v 14 = m.v 247 → ¬ m.v 30 = m.v 119 → ¬ m.v 55 = m.v 94 → ¬ m.v 11 = m.v 247 → ¬ m.v 30 = m.v 95 → ¬ m.v 31 = m.v 94 → ¬ m.v 11 = m.v 119 → ¬ m.v 14 = m.v 95 → ¬ m.v 15 = m.v 94 → ¬ m.v 11 = m.v 55 → ¬ m.v 14 = m.v 31 → ¬ m.v 15 = m.v 30 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 3, 6, 7]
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

theorem c7297 (m : Model) : ¬ m.v 14 = m.v 302 → ¬ m.v 38 = m.v 110 → ¬ m.v 46 = m.v 102 → ¬ m.v 13 = m.v 302 → ¬ m.v 37 = m.v 110 → ¬ m.v 46 = m.v 101 → ¬ m.v 12 = m.v 302 → ¬ m.v 37 = m.v 102 → ¬ m.v 38 = m.v 101 → ¬ m.v 12 = m.v 110 → ¬ m.v 13 = m.v 102 → ¬ m.v 14 = m.v 101 → ¬ m.v 12 = m.v 46 → ¬ m.v 13 = m.v 38 → ¬ m.v 14 = m.v 37 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 4, 5, 6]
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

theorem c7298 (m : Model) : ¬ m.v 15 = m.v 303 → ¬ m.v 39 = m.v 111 → ¬ m.v 47 = m.v 103 → ¬ m.v 13 = m.v 303 → ¬ m.v 37 = m.v 111 → ¬ m.v 47 = m.v 101 → ¬ m.v 12 = m.v 303 → ¬ m.v 37 = m.v 103 → ¬ m.v 39 = m.v 101 → ¬ m.v 12 = m.v 111 → ¬ m.v 13 = m.v 103 → ¬ m.v 15 = m.v 101 → ¬ m.v 12 = m.v 47 → ¬ m.v 13 = m.v 39 → ¬ m.v 15 = m.v 37 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 4, 5, 7]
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

theorem c7299 (m : Model) : ¬ m.v 15 = m.v 311 → ¬ m.v 39 = m.v 119 → ¬ m.v 55 = m.v 103 → ¬ m.v 14 = m.v 311 → ¬ m.v 38 = m.v 119 → ¬ m.v 55 = m.v 102 → ¬ m.v 12 = m.v 311 → ¬ m.v 38 = m.v 103 → ¬ m.v 39 = m.v 102 → ¬ m.v 12 = m.v 119 → ¬ m.v 14 = m.v 103 → ¬ m.v 15 = m.v 102 → ¬ m.v 12 = m.v 55 → ¬ m.v 14 = m.v 39 → ¬ m.v 15 = m.v 38 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 4, 6, 7]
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

theorem c7300 (m : Model) : ¬ m.v 15 = m.v 375 → ¬ m.v 47 = m.v 119 → ¬ m.v 55 = m.v 111 → ¬ m.v 14 = m.v 375 → ¬ m.v 46 = m.v 119 → ¬ m.v 55 = m.v 110 → ¬ m.v 13 = m.v 375 → ¬ m.v 46 = m.v 111 → ¬ m.v 47 = m.v 110 → ¬ m.v 13 = m.v 119 → ¬ m.v 14 = m.v 111 → ¬ m.v 15 = m.v 110 → ¬ m.v 13 = m.v 55 → ¬ m.v 14 = m.v 47 → ¬ m.v 15 = m.v 46 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 5, 6, 7]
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

theorem c7301 (m : Model) : ¬ m.v 21 = m.v 229 → ¬ m.v 29 = m.v 165 → ¬ m.v 37 = m.v 157 → ¬ m.v 20 = m.v 229 → ¬ m.v 28 = m.v 165 → ¬ m.v 37 = m.v 156 → ¬ m.v 19 = m.v 229 → ¬ m.v 28 = m.v 157 → ¬ m.v 29 = m.v 156 → ¬ m.v 19 = m.v 165 → ¬ m.v 20 = m.v 157 → ¬ m.v 21 = m.v 156 → ¬ m.v 19 = m.v 37 → ¬ m.v 20 = m.v 29 → ¬ m.v 21 = m.v 28 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 4, 5]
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

theorem c7303 (m : Model) : ¬ m.v 23 = m.v 231 → ¬ m.v 31 = m.v 167 → ¬ m.v 39 = m.v 159 → ¬ m.v 20 = m.v 231 → ¬ m.v 28 = m.v 167 → ¬ m.v 39 = m.v 156 → ¬ m.v 19 = m.v 231 → ¬ m.v 28 = m.v 159 → ¬ m.v 31 = m.v 156 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 159 → ¬ m.v 23 = m.v 156 → ¬ m.v 19 = m.v 39 → ¬ m.v 20 = m.v 31 → ¬ m.v 23 = m.v 28 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 4, 7]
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

theorem c7304 (m : Model) : ¬ m.v 22 = m.v 238 → ¬ m.v 30 = m.v 174 → ¬ m.v 46 = m.v 158 → ¬ m.v 21 = m.v 238 → ¬ m.v 29 = m.v 174 → ¬ m.v 46 = m.v 157 → ¬ m.v 19 = m.v 238 → ¬ m.v 29 = m.v 158 → ¬ m.v 30 = m.v 157 → ¬ m.v 19 = m.v 174 → ¬ m.v 21 = m.v 158 → ¬ m.v 22 = m.v 157 → ¬ m.v 19 = m.v 46 → ¬ m.v 21 = m.v 30 → ¬ m.v 22 = m.v 29 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 5, 6]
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

theorem c7305 (m : Model) : ¬ m.v 23 = m.v 239 → ¬ m.v 31 = m.v 175 → ¬ m.v 47 = m.v 159 → ¬ m.v 21 = m.v 239 → ¬ m.v 29 = m.v 175 → ¬ m.v 47 = m.v 157 → ¬ m.v 19 = m.v 239 → ¬ m.v 29 = m.v 159 → ¬ m.v 31 = m.v 157 → ¬ m.v 19 = m.v 175 → ¬ m.v 21 = m.v 159 → ¬ m.v 23 = m.v 157 → ¬ m.v 19 = m.v 47 → ¬ m.v 21 = m.v 31 → ¬ m.v 23 = m.v 29 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 5, 7]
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

theorem c7306 (m : Model) : ¬ m.v 23 = m.v 247 → ¬ m.v 31 = m.v 183 → ¬ m.v 55 = m.v 159 → ¬ m.v 22 = m.v 247 → ¬ m.v 30 = m.v 183 → ¬ m.v 55 = m.v 158 → ¬ m.v 19 = m.v 247 → ¬ m.v 30 = m.v 159 → ¬ m.v 31 = m.v 158 → ¬ m.v 19 = m.v 183 → ¬ m.v 22 = m.v 159 → ¬ m.v 23 = m.v 158 → ¬ m.v 19 = m.v 55 → ¬ m.v 22 = m.v 31 → ¬ m.v 23 = m.v 30 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 6, 7]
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

theorem c7308 (m : Model) : ¬ m.v 23 = m.v 303 → ¬ m.v 39 = m.v 175 → ¬ m.v 47 = m.v 167 → ¬ m.v 21 = m.v 303 → ¬ m.v 37 = m.v 175 → ¬ m.v 47 = m.v 165 → ¬ m.v 20 = m.v 303 → ¬ m.v 37 = m.v 167 → ¬ m.v 39 = m.v 165 → ¬ m.v 20 = m.v 175 → ¬ m.v 21 = m.v 167 → ¬ m.v 23 = m.v 165 → ¬ m.v 20 = m.v 47 → ¬ m.v 21 = m.v 39 → ¬ m.v 23 = m.v 37 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 4, 5, 7]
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

theorem c7309 (m : Model) : ¬ m.v 23 = m.v 311 → ¬ m.v 39 = m.v 183 → ¬ m.v 55 = m.v 167 → ¬ m.v 22 = m.v 311 → ¬ m.v 38 = m.v 183 → ¬ m.v 55 = m.v 166 → ¬ m.v 20 = m.v 311 → ¬ m.v 38 = m.v 167 → ¬ m.v 39 = m.v 166 → ¬ m.v 20 = m.v 183 → ¬ m.v 22 = m.v 167 → ¬ m.v 23 = m.v 166 → ¬ m.v 20 = m.v 55 → ¬ m.v 22 = m.v 39 → ¬ m.v 23 = m.v 38 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 4, 6, 7]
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

theorem c7311 (m : Model) : ¬ m.v 30 = m.v 302 → ¬ m.v 38 = m.v 238 → ¬ m.v 46 = m.v 230 → ¬ m.v 29 = m.v 302 → ¬ m.v 37 = m.v 238 → ¬ m.v 46 = m.v 229 → ¬ m.v 28 = m.v 302 → ¬ m.v 37 = m.v 230 → ¬ m.v 38 = m.v 229 → ¬ m.v 28 = m.v 238 → ¬ m.v 29 = m.v 230 → ¬ m.v 30 = m.v 229 → ¬ m.v 28 = m.v 46 → ¬ m.v 29 = m.v 38 → ¬ m.v 30 = m.v 37 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 4, 5, 6]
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

theorem c7312 (m : Model) : ¬ m.v 31 = m.v 303 → ¬ m.v 39 = m.v 239 → ¬ m.v 47 = m.v 231 → ¬ m.v 29 = m.v 303 → ¬ m.v 37 = m.v 239 → ¬ m.v 47 = m.v 229 → ¬ m.v 28 = m.v 303 → ¬ m.v 37 = m.v 231 → ¬ m.v 39 = m.v 229 → ¬ m.v 28 = m.v 239 → ¬ m.v 29 = m.v 231 → ¬ m.v 31 = m.v 229 → ¬ m.v 28 = m.v 47 → ¬ m.v 29 = m.v 39 → ¬ m.v 31 = m.v 37 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 4, 5, 7]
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

theorem c7313 (m : Model) : ¬ m.v 31 = m.v 311 → ¬ m.v 39 = m.v 247 → ¬ m.v 55 = m.v 231 → ¬ m.v 30 = m.v 311 → ¬ m.v 38 = m.v 247 → ¬ m.v 55 = m.v 230 → ¬ m.v 28 = m.v 311 → ¬ m.v 38 = m.v 231 → ¬ m.v 39 = m.v 230 → ¬ m.v 28 = m.v 247 → ¬ m.v 30 = m.v 231 → ¬ m.v 31 = m.v 230 → ¬ m.v 28 = m.v 55 → ¬ m.v 30 = m.v 39 → ¬ m.v 31 = m.v 38 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 4, 6, 7]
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

theorem c7314 (m : Model) : ¬ m.v 31 = m.v 375 → ¬ m.v 47 = m.v 247 → ¬ m.v 55 = m.v 239 → ¬ m.v 30 = m.v 375 → ¬ m.v 46 = m.v 247 → ¬ m.v 55 = m.v 238 → ¬ m.v 29 = m.v 375 → ¬ m.v 46 = m.v 239 → ¬ m.v 47 = m.v 238 → ¬ m.v 29 = m.v 247 → ¬ m.v 30 = m.v 239 → ¬ m.v 31 = m.v 238 → ¬ m.v 29 = m.v 55 → ¬ m.v 30 = m.v 47 → ¬ m.v 31 = m.v 46 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 5, 6, 7]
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

theorem c7315 (m : Model) : ¬ m.v 39 = m.v 375 → ¬ m.v 47 = m.v 311 → ¬ m.v 55 = m.v 303 → ¬ m.v 38 = m.v 375 → ¬ m.v 46 = m.v 311 → ¬ m.v 55 = m.v 302 → ¬ m.v 37 = m.v 375 → ¬ m.v 46 = m.v 303 → ¬ m.v 47 = m.v 302 → ¬ m.v 37 = m.v 311 → ¬ m.v 38 = m.v 303 → ¬ m.v 39 = m.v 302 → ¬ m.v 37 = m.v 55 → ¬ m.v 38 = m.v 47 → ¬ m.v 39 = m.v 46 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 4, 5, 6, 7]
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

theorem c7316 (m : Model) : ¬ m.v 85 = m.v 229 → ¬ m.v 93 = m.v 165 → ¬ m.v 101 = m.v 157 → ¬ m.v 84 = m.v 229 → ¬ m.v 92 = m.v 165 → ¬ m.v 101 = m.v 156 → ¬ m.v 83 = m.v 229 → ¬ m.v 92 = m.v 157 → ¬ m.v 93 = m.v 156 → ¬ m.v 83 = m.v 165 → ¬ m.v 84 = m.v 157 → ¬ m.v 85 = m.v 156 → ¬ m.v 83 = m.v 101 → ¬ m.v 84 = m.v 93 → ¬ m.v 85 = m.v 92 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 4, 5]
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

theorem c7317 (m : Model) : ¬ m.v 86 = m.v 230 → ¬ m.v 94 = m.v 166 → ¬ m.v 102 = m.v 158 → ¬ m.v 84 = m.v 230 → ¬ m.v 92 = m.v 166 → ¬ m.v 102 = m.v 156 → ¬ m.v 83 = m.v 230 → ¬ m.v 92 = m.v 158 → ¬ m.v 94 = m.v 156 → ¬ m.v 83 = m.v 166 → ¬ m.v 84 = m.v 158 → ¬ m.v 86 = m.v 156 → ¬ m.v 83 = m.v 102 → ¬ m.v 84 = m.v 94 → ¬ m.v 86 = m.v 92 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 4, 6]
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

theorem c7318 (m : Model) : ¬ m.v 87 = m.v 231 → ¬ m.v 95 = m.v 167 → ¬ m.v 103 = m.v 159 → ¬ m.v 84 = m.v 231 → ¬ m.v 92 = m.v 167 → ¬ m.v 103 = m.v 156 → ¬ m.v 83 = m.v 231 → ¬ m.v 92 = m.v 159 → ¬ m.v 95 = m.v 156 → ¬ m.v 83 = m.v 167 → ¬ m.v 84 = m.v 159 → ¬ m.v 87 = m.v 156 → ¬ m.v 83 = m.v 103 → ¬ m.v 84 = m.v 95 → ¬ m.v 87 = m.v 92 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 4, 7]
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

theorem c7319 (m : Model) : ¬ m.v 86 = m.v 238 → ¬ m.v 94 = m.v 174 → ¬ m.v 110 = m.v 158 → ¬ m.v 85 = m.v 238 → ¬ m.v 93 = m.v 174 → ¬ m.v 110 = m.v 157 → ¬ m.v 83 = m.v 238 → ¬ m.v 93 = m.v 158 → ¬ m.v 94 = m.v 157 → ¬ m.v 83 = m.v 174 → ¬ m.v 85 = m.v 158 → ¬ m.v 86 = m.v 157 → ¬ m.v 83 = m.v 110 → ¬ m.v 85 = m.v 94 → ¬ m.v 86 = m.v 93 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 5, 6]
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

theorem c7320 (m : Model) : ¬ m.v 87 = m.v 239 → ¬ m.v 95 = m.v 175 → ¬ m.v 111 = m.v 159 → ¬ m.v 85 = m.v 239 → ¬ m.v 93 = m.v 175 → ¬ m.v 111 = m.v 157 → ¬ m.v 83 = m.v 239 → ¬ m.v 93 = m.v 159 → ¬ m.v 95 = m.v 157 → ¬ m.v 83 = m.v 175 → ¬ m.v 85 = m.v 159 → ¬ m.v 87 = m.v 157 → ¬ m.v 83 = m.v 111 → ¬ m.v 85 = m.v 95 → ¬ m.v 87 = m.v 93 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 5, 7]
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

theorem c7321 (m : Model) : ¬ m.v 87 = m.v 247 → ¬ m.v 95 = m.v 183 → ¬ m.v 119 = m.v 159 → ¬ m.v 86 = m.v 247 → ¬ m.v 94 = m.v 183 → ¬ m.v 119 = m.v 158 → ¬ m.v 83 = m.v 247 → ¬ m.v 94 = m.v 159 → ¬ m.v 95 = m.v 158 → ¬ m.v 83 = m.v 183 → ¬ m.v 86 = m.v 159 → ¬ m.v 87 = m.v 158 → ¬ m.v 83 = m.v 119 → ¬ m.v 86 = m.v 95 → ¬ m.v 87 = m.v 94 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 6, 7]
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

theorem c7322 (m : Model) : ¬ m.v 86 = m.v 302 → ¬ m.v 102 = m.v 174 → ¬ m.v 110 = m.v 166 → ¬ m.v 85 = m.v 302 → ¬ m.v 101 = m.v 174 → ¬ m.v 110 = m.v 165 → ¬ m.v 84 = m.v 302 → ¬ m.v 101 = m.v 166 → ¬ m.v 102 = m.v 165 → ¬ m.v 84 = m.v 174 → ¬ m.v 85 = m.v 166 → ¬ m.v 86 = m.v 165 → ¬ m.v 84 = m.v 110 → ¬ m.v 85 = m.v 102 → ¬ m.v 86 = m.v 101 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 4, 5, 6]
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

theorem c7323 (m : Model) : ¬ m.v 87 = m.v 303 → ¬ m.v 103 = m.v 175 → ¬ m.v 111 = m.v 167 → ¬ m.v 85 = m.v 303 → ¬ m.v 101 = m.v 175 → ¬ m.v 111 = m.v 165 → ¬ m.v 84 = m.v 303 → ¬ m.v 101 = m.v 167 → ¬ m.v 103 = m.v 165 → ¬ m.v 84 = m.v 175 → ¬ m.v 85 = m.v 167 → ¬ m.v 87 = m.v 165 → ¬ m.v 84 = m.v 111 → ¬ m.v 85 = m.v 103 → ¬ m.v 87 = m.v 101 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 4, 5, 7]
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

theorem c7324 (m : Model) : ¬ m.v 87 = m.v 311 → ¬ m.v 103 = m.v 183 → ¬ m.v 119 = m.v 167 → ¬ m.v 86 = m.v 311 → ¬ m.v 102 = m.v 183 → ¬ m.v 119 = m.v 166 → ¬ m.v 84 = m.v 311 → ¬ m.v 102 = m.v 167 → ¬ m.v 103 = m.v 166 → ¬ m.v 84 = m.v 183 → ¬ m.v 86 = m.v 167 → ¬ m.v 87 = m.v 166 → ¬ m.v 84 = m.v 119 → ¬ m.v 86 = m.v 103 → ¬ m.v 87 = m.v 102 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 4, 6, 7]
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

theorem c7325 (m : Model) : ¬ m.v 87 = m.v 375 → ¬ m.v 111 = m.v 183 → ¬ m.v 119 = m.v 175 → ¬ m.v 86 = m.v 375 → ¬ m.v 110 = m.v 183 → ¬ m.v 119 = m.v 174 → ¬ m.v 85 = m.v 375 → ¬ m.v 110 = m.v 175 → ¬ m.v 111 = m.v 174 → ¬ m.v 85 = m.v 183 → ¬ m.v 86 = m.v 175 → ¬ m.v 87 = m.v 174 → ¬ m.v 85 = m.v 119 → ¬ m.v 86 = m.v 111 → ¬ m.v 87 = m.v 110 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 5, 6, 7]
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

theorem c7326 (m : Model) : ¬ m.v 94 = m.v 302 → ¬ m.v 102 = m.v 238 → ¬ m.v 110 = m.v 230 → ¬ m.v 93 = m.v 302 → ¬ m.v 101 = m.v 238 → ¬ m.v 110 = m.v 229 → ¬ m.v 92 = m.v 302 → ¬ m.v 101 = m.v 230 → ¬ m.v 102 = m.v 229 → ¬ m.v 92 = m.v 238 → ¬ m.v 93 = m.v 230 → ¬ m.v 94 = m.v 229 → ¬ m.v 92 = m.v 110 → ¬ m.v 93 = m.v 102 → ¬ m.v 94 = m.v 101 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 4, 5, 6]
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

theorem c7327 (m : Model) : ¬ m.v 95 = m.v 303 → ¬ m.v 103 = m.v 239 → ¬ m.v 111 = m.v 231 → ¬ m.v 93 = m.v 303 → ¬ m.v 101 = m.v 239 → ¬ m.v 111 = m.v 229 → ¬ m.v 92 = m.v 303 → ¬ m.v 101 = m.v 231 → ¬ m.v 103 = m.v 229 → ¬ m.v 92 = m.v 239 → ¬ m.v 93 = m.v 231 → ¬ m.v 95 = m.v 229 → ¬ m.v 92 = m.v 111 → ¬ m.v 93 = m.v 103 → ¬ m.v 95 = m.v 101 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 4, 5, 7]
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

theorem c7328 (m : Model) : ¬ m.v 95 = m.v 311 → ¬ m.v 103 = m.v 247 → ¬ m.v 119 = m.v 231 → ¬ m.v 94 = m.v 311 → ¬ m.v 102 = m.v 247 → ¬ m.v 119 = m.v 230 → ¬ m.v 92 = m.v 311 → ¬ m.v 102 = m.v 231 → ¬ m.v 103 = m.v 230 → ¬ m.v 92 = m.v 247 → ¬ m.v 94 = m.v 231 → ¬ m.v 95 = m.v 230 → ¬ m.v 92 = m.v 119 → ¬ m.v 94 = m.v 103 → ¬ m.v 95 = m.v 102 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 4, 6, 7]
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

theorem c7329 (m : Model) : ¬ m.v 95 = m.v 375 → ¬ m.v 111 = m.v 247 → ¬ m.v 119 = m.v 239 → ¬ m.v 94 = m.v 375 → ¬ m.v 110 = m.v 247 → ¬ m.v 119 = m.v 238 → ¬ m.v 93 = m.v 375 → ¬ m.v 110 = m.v 239 → ¬ m.v 111 = m.v 238 → ¬ m.v 93 = m.v 247 → ¬ m.v 94 = m.v 239 → ¬ m.v 95 = m.v 238 → ¬ m.v 93 = m.v 119 → ¬ m.v 94 = m.v 111 → ¬ m.v 95 = m.v 110 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 5, 6, 7]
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


end RectangularCircumradii.Signed.Eight
