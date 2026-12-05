import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4138 (m : Model) : 1 < m.q 122 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 1, 4, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4148 (m : Model) : 1 < m.q 194 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 2, 3, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4150 (m : Model) : 1 < m.q 203 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 2, 4, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4152 (m : Model) : 1 < m.q 284 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![0, 3, 4, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4162 (m : Model) : 1 < m.q 923 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![1, 2, 3, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4164 (m : Model) : 1 < m.q 932 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![1, 2, 4, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4166 (m : Model) : 1 < m.q 1013 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![1, 3, 4, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4168 (m : Model) : 1 < m.q 1742 → False := by
  intro h
  let v : Fin 7 → Fin 9 := ![2, 3, 4, 5, 6, 7, 8]
  have vi : StrictMono v := by decide
  obtain ⟨f,fi,good⟩ := good_seven_boundary (m.x ∘ v) (fun i => m.hp _) (m.ord.comp vi) (Or.inl h)
  exact m.bad ⟨v ∘ f,vi.injective.comp fi,good⟩

theorem c4187 (m : Model) : m.v 15 = m.v 195 → m.v 197 ≤ m.v 17 → False := by
  intro e alt
  rw [perm601 m, perm623 m] at e
  rw [perm823 m, perm801 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c4193 (m : Model) : m.v 16 = m.v 196 → m.v 197 ≤ m.v 17 → False := by
  intro e alt
  rw [perm701 m, perm723 m] at e
  rw [perm823 m, perm801 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c4227 (m : Model) : m.v 24 = m.v 114 → m.v 116 ≤ m.v 26 → False := by
  intro e alt
  rw [perm602 m, perm613 m] at e
  rw [perm813 m, perm802 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c4233 (m : Model) : m.v 25 = m.v 115 → m.v 116 ≤ m.v 26 → False := by
  intro e alt
  rw [perm702 m, perm713 m] at e
  rw [perm813 m, perm802 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c4263 (m : Model) : m.v 32 = m.v 104 → ¬ m.outer 102 → m.v 31 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4264 (m : Model) : m.v 32 = m.v 104 → m.outer 102 → m.v 33 ≤ m.v 105 → False := by
  intro e p alt
  rw [perm503 m, perm512 m] at e
  rw [perm603 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4272 (m : Model) : m.v 33 = m.v 105 → m.outer 102 → m.v 103 ≤ m.v 31 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm412 m, perm403 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c4273 (m : Model) : m.v 33 = m.v 105 → ¬ m.outer 102 → m.v 31 ≤ m.v 103 → False := by
  intro e p alt
  rw [perm603 m, perm612 m] at e
  rw [perm403 m, perm412 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4301 (m : Model) : m.v 31 = m.v 103 → m.v 33 = m.v 105 → False := by
  intro e e₂
  rw [perm403 m, perm412 m] at e
  rw [perm603 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 9) ≠ 6) (one_anchor (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4304 (m : Model) : m.v 32 = m.v 104 → m.v 33 = m.v 105 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm603 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 9) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4305 (m : Model) : m.v 32 = m.v 104 → m.v 34 = m.v 106 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 9) ≠ 7) (one_anchor (m.hp 5) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4306 (m : Model) : m.v 32 = m.v 104 → m.v 35 = m.v 107 → False := by
  intro e e₂
  rw [perm503 m, perm512 m] at e
  rw [perm803 m, perm812 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 9) ≠ 8) (one_anchor (m.hp 5) (m.hp 8) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4307 (m : Model) : m.v 33 = m.v 105 → m.v 34 = m.v 106 → False := by
  intro e e₂
  rw [perm603 m, perm612 m] at e
  rw [perm703 m, perm712 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 9) ≠ 7) (one_anchor (m.hp 6) (m.hp 7) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4308 (m : Model) : m.v 33 = m.v 105 → m.v 35 = m.v 107 → False := by
  intro e e₂
  rw [perm603 m, perm612 m] at e
  rw [perm803 m, perm812 m] at e₂
  exact m.ord.injective.ne (by decide : (6 : Fin 9) ≠ 8) (one_anchor (m.hp 6) (m.hp 8) (m.hp 0) (m.hp 3) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4403 (m : Model) : m.v 41 = m.v 104 → ¬ m.outer 103 → m.v 31 ≤ m.v 102 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm304 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c4404 (m : Model) : m.v 41 = m.v 104 → m.outer 103 → m.v 42 ≤ m.v 105 → False := by
  intro e p alt
  rw [perm504 m, perm512 m] at e
  rw [perm604 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c4440 (m : Model) : m.v 31 = m.v 102 → m.v 41 = m.v 104 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm504 m, perm512 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 9) ≠ 5) (one_anchor (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4441 (m : Model) : m.v 31 = m.v 102 → m.v 42 = m.v 105 → False := by
  intro e e₂
  rw [perm304 m, perm312 m] at e
  rw [perm604 m, perm612 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 9) ≠ 6) (one_anchor (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 2) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c4592 (m : Model) : m.v 12 = m.v 195 → m.v 204 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm326 m] at e
  rw [perm426 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c4632 (m : Model) : m.v 21 = m.v 114 → m.v 123 ≤ m.v 22 → False := by
  intro e alt
  rw [perm302 m, perm316 m] at e
  rw [perm416 m, perm402 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c4633 (m : Model) : m.v 21 = m.v 114 → m.v 132 ≤ m.v 23 → False := by
  intro e alt
  rw [perm302 m, perm316 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c4639 (m : Model) : m.v 22 = m.v 123 → m.v 132 ≤ m.v 23 → False := by
  intro e alt
  rw [perm402 m, perm416 m] at e
  rw [perm516 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c4732 (m : Model) : m.v 12 = m.v 196 → m.v 205 ≤ m.v 13 → False := by
  intro e alt
  rw [perm301 m, perm327 m] at e
  rw [perm427 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 2)
  · exact alt

theorem c4913 (m : Model) : m.v 21 = m.v 116 → m.v 134 ≤ m.v 23 → False := by
  intro e alt
  rw [perm302 m, perm318 m] at e
  rw [perm518 m, perm502 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 1) (m.hp 8) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 1)
  · exact alt

theorem c5140 (m : Model) : m.v 22 = m.v 102 → m.v 41 = m.v 113 → False := by
  intro e e₂
  rw [perm204 m, perm213 m] at e
  rw [perm504 m, perm513 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 9) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5144 (m : Model) : m.v 41 = m.v 113 → m.v 42 = m.v 114 → False := by
  intro e e₂
  rw [perm504 m, perm513 m] at e
  rw [perm604 m, perm613 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 9) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 1) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5292 (m : Model) : m.v 11 = m.v 195 → m.v 285 ≤ m.v 13 → False := by
  intro e alt
  rw [perm201 m, perm236 m] at e
  rw [perm436 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c5293 (m : Model) : m.v 11 = m.v 195 → m.v 294 ≤ m.v 14 → False := by
  intro e alt
  rw [perm201 m, perm236 m] at e
  rw [perm536 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c5333 (m : Model) : m.v 21 = m.v 105 → m.v 132 ≤ m.v 32 → False := by
  intro e alt
  rw [perm203 m, perm216 m] at e
  rw [perm516 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c5432 (m : Model) : m.v 11 = m.v 196 → m.v 286 ≤ m.v 13 → False := by
  intro e alt
  rw [perm201 m, perm237 m] at e
  rw [perm437 m, perm401 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 7) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c5573 (m : Model) : m.v 11 = m.v 197 → m.v 296 ≤ m.v 14 → False := by
  intro e alt
  rw [perm201 m, perm238 m] at e
  rw [perm538 m, perm501 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 8) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 3)
  · exact alt

theorem c5613 (m : Model) : m.v 21 = m.v 107 → m.v 134 ≤ m.v 32 → False := by
  intro e alt
  rw [perm203 m, perm218 m] at e
  rw [perm518 m, perm503 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 1) (m.hp 8) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 1)
  · exact alt

theorem c5802 (m : Model) : m.v 32 = m.v 112 → m.outer 122 → m.v 103 ≤ m.v 23 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm214 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5805 (m : Model) : m.v 32 = m.v 112 → ¬ m.outer 122 → m.v 123 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm614 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5809 (m : Model) : m.v 32 = m.v 112 → ¬ m.outer 122 → m.v 125 ≤ m.v 53 → False := by
  intro e p alt
  rw [perm305 m, perm314 m] at e
  rw [perm814 m, perm805 m] at alt
  apply strict_cross (m.hp 8) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5840 (m : Model) : m.v 23 = m.v 103 → m.v 32 = m.v 112 → False := by
  intro e e₂
  rw [perm205 m, perm214 m] at e
  rw [perm305 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 9) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c5852 (m : Model) : m.v 11 = m.v 204 → m.v 285 ≤ m.v 12 → False := by
  intro e alt
  rw [perm201 m, perm246 m] at e
  rw [perm346 m, perm301 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 1) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 1) (m.hp 4)
  · exact alt

theorem c5892 (m : Model) : m.v 22 = m.v 105 → m.v 114 ≤ m.v 31 → False := by
  intro e alt
  rw [perm204 m, perm216 m] at e
  rw [perm316 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 1)
  · exact alt

theorem c5932 (m : Model) : m.v 24 = m.v 103 → m.outer 123 → m.v 33 ≤ m.v 112 → False := by
  intro e p alt
  rw [perm206 m, perm214 m] at e
  rw [perm306 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5939 (m : Model) : m.v 24 = m.v 103 → ¬ m.outer 123 → m.v 125 ≤ m.v 62 → False := by
  intro e p alt
  rw [perm206 m, perm214 m] at e
  rw [perm814 m, perm806 m] at alt
  apply strict_cross (m.hp 8) (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5942 (m : Model) : m.v 33 = m.v 112 → m.outer 123 → m.v 103 ≤ m.v 24 → False := by
  intro e p alt
  rw [perm306 m, perm314 m] at e
  rw [perm214 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c5944 (m : Model) : m.v 33 = m.v 112 → m.outer 123 → m.v 51 ≤ m.v 122 → False := by
  intro e p alt
  rw [perm306 m, perm314 m] at e
  rw [perm506 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 5))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c5949 (m : Model) : m.v 33 = m.v 112 → ¬ m.outer 123 → m.v 125 ≤ m.v 62 → False := by
  intro e p alt
  rw [perm306 m, perm314 m] at e
  rw [perm814 m, perm806 m] at alt
  apply strict_cross (m.hp 8) (m.hp 3) (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 8))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c5980 (m : Model) : m.v 24 = m.v 103 → m.v 33 = m.v 112 → False := by
  intro e e₂
  rw [perm206 m, perm214 m] at e
  rw [perm306 m, perm314 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 9) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c6312 (m : Model) : m.v 23 = m.v 105 → m.v 114 ≤ m.v 32 → False := by
  intro e alt
  rw [perm205 m, perm216 m] at e
  rw [perm316 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 1) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 1)
  · exact alt

theorem c6362 (m : Model) : m.v 33 = m.v 113 → m.outer 132 → m.v 104 ≤ m.v 24 → False := by
  intro e p alt
  rw [perm306 m, perm315 m] at e
  rw [perm215 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 9) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c6365 (m : Model) : m.v 33 = m.v 113 → ¬ m.outer 132 → m.v 122 ≤ m.v 42 → False := by
  intro e p alt
  rw [perm306 m, perm315 m] at e
  rw [perm415 m, perm406 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 9) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c6400 (m : Model) : m.v 24 = m.v 104 → m.v 33 = m.v 113 → False := by
  intro e e₂
  rw [perm206 m, perm215 m] at e
  rw [perm306 m, perm315 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 9) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c7133 (m : Model) : m.v 25 = m.v 286 → m.v 287 ≤ m.v 26 → False := by
  intro e alt
  rw [perm702 m, perm734 m] at e
  rw [perm834 m, perm802 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c7166 (m : Model) : m.v 33 = m.v 204 → m.v 205 ≤ m.v 34 → False := by
  intro e alt
  rw [perm603 m, perm624 m] at e
  rw [perm724 m, perm703 m] at alt
  apply strict_cross (m.hp 7) (m.hp 6) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 7))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c7173 (m : Model) : m.v 34 = m.v 205 → m.v 206 ≤ m.v 35 → False := by
  intro e alt
  rw [perm703 m, perm724 m] at e
  rw [perm824 m, perm803 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c7202 (m : Model) : m.v 41 = m.v 194 → m.outer 193 → m.v 102 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7205 (m : Model) : m.v 41 = m.v 194 → ¬ m.outer 193 → m.v 195 ≤ m.v 42 → False := by
  intro e p alt
  rw [perm504 m, perm523 m] at e
  rw [perm623 m, perm604 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7212 (m : Model) : m.v 42 = m.v 195 → m.outer 193 → m.v 102 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm604 m, perm623 m] at e
  rw [perm123 m, perm104 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 9) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c7215 (m : Model) : m.v 42 = m.v 195 → ¬ m.outer 193 → m.v 41 ≤ m.v 194 → False := by
  intro e p alt
  rw [perm604 m, perm623 m] at e
  rw [perm504 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 9) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7267 (m : Model) : m.v 24 = m.v 294 → m.v 296 ≤ m.v 26 → False := by
  intro e alt
  rw [perm602 m, perm635 m] at e
  rw [perm835 m, perm802 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c7273 (m : Model) : m.v 25 = m.v 295 → m.v 296 ≤ m.v 26 → False := by
  intro e alt
  rw [perm702 m, perm735 m] at e
  rw [perm835 m, perm802 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c7307 (m : Model) : m.v 33 = m.v 213 → m.v 215 ≤ m.v 35 → False := by
  intro e alt
  rw [perm603 m, perm625 m] at e
  rw [perm825 m, perm803 m] at alt
  apply strict_cross (m.hp 8) (m.hp 6) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (6 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c7313 (m : Model) : m.v 34 = m.v 214 → m.v 215 ≤ m.v 35 → False := by
  intro e alt
  rw [perm703 m, perm725 m] at e
  rw [perm825 m, perm803 m] at alt
  apply strict_cross (m.hp 8) (m.hp 7) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (7 : Fin 9) < 8))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c7332 (m : Model) : m.v 14 = m.v 102 → m.outer 194 → m.v 41 ≤ m.v 193 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm405 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c7335 (m : Model) : m.v 14 = m.v 102 → ¬ m.outer 194 → m.v 195 ≤ m.v 51 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm623 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c7337 (m : Model) : m.v 14 = m.v 102 → ¬ m.outer 194 → m.v 196 ≤ m.v 52 → False := by
  intro e p alt
  rw [perm105 m, perm123 m] at e
  rw [perm723 m, perm705 m] at alt
  apply strict_cross (m.hp 7) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 9) < 7))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt


end RectangularCircumradii.Signed.Nine
