import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c7330 (m : Model) : ¬ m.v 103 = m.v 375 → ¬ m.v 111 = m.v 311 → ¬ m.v 119 = m.v 303 → ¬ m.v 102 = m.v 375 → ¬ m.v 110 = m.v 311 → ¬ m.v 119 = m.v 302 → ¬ m.v 101 = m.v 375 → ¬ m.v 110 = m.v 303 → ¬ m.v 111 = m.v 302 → ¬ m.v 101 = m.v 311 → ¬ m.v 102 = m.v 303 → ¬ m.v 103 = m.v 302 → ¬ m.v 101 = m.v 119 → ¬ m.v 102 = m.v 111 → ¬ m.v 103 = m.v 110 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 4, 5, 6, 7]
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

theorem c7331 (m : Model) : ¬ m.v 158 = m.v 302 → ¬ m.v 166 = m.v 238 → ¬ m.v 174 = m.v 230 → ¬ m.v 157 = m.v 302 → ¬ m.v 165 = m.v 238 → ¬ m.v 174 = m.v 229 → ¬ m.v 156 = m.v 302 → ¬ m.v 165 = m.v 230 → ¬ m.v 166 = m.v 229 → ¬ m.v 156 = m.v 238 → ¬ m.v 157 = m.v 230 → ¬ m.v 158 = m.v 229 → ¬ m.v 156 = m.v 174 → ¬ m.v 157 = m.v 166 → ¬ m.v 158 = m.v 165 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 4, 5, 6]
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

theorem c7332 (m : Model) : ¬ m.v 159 = m.v 303 → ¬ m.v 167 = m.v 239 → ¬ m.v 175 = m.v 231 → ¬ m.v 157 = m.v 303 → ¬ m.v 165 = m.v 239 → ¬ m.v 175 = m.v 229 → ¬ m.v 156 = m.v 303 → ¬ m.v 165 = m.v 231 → ¬ m.v 167 = m.v 229 → ¬ m.v 156 = m.v 239 → ¬ m.v 157 = m.v 231 → ¬ m.v 159 = m.v 229 → ¬ m.v 156 = m.v 175 → ¬ m.v 157 = m.v 167 → ¬ m.v 159 = m.v 165 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 4, 5, 7]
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

theorem c7333 (m : Model) : ¬ m.v 159 = m.v 311 → ¬ m.v 167 = m.v 247 → ¬ m.v 183 = m.v 231 → ¬ m.v 158 = m.v 311 → ¬ m.v 166 = m.v 247 → ¬ m.v 183 = m.v 230 → ¬ m.v 156 = m.v 311 → ¬ m.v 166 = m.v 231 → ¬ m.v 167 = m.v 230 → ¬ m.v 156 = m.v 247 → ¬ m.v 158 = m.v 231 → ¬ m.v 159 = m.v 230 → ¬ m.v 156 = m.v 183 → ¬ m.v 158 = m.v 167 → ¬ m.v 159 = m.v 166 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 4, 6, 7]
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

theorem c7334 (m : Model) : ¬ m.v 159 = m.v 375 → ¬ m.v 175 = m.v 247 → ¬ m.v 183 = m.v 239 → ¬ m.v 158 = m.v 375 → ¬ m.v 174 = m.v 247 → ¬ m.v 183 = m.v 238 → ¬ m.v 157 = m.v 375 → ¬ m.v 174 = m.v 239 → ¬ m.v 175 = m.v 238 → ¬ m.v 157 = m.v 247 → ¬ m.v 158 = m.v 239 → ¬ m.v 159 = m.v 238 → ¬ m.v 157 = m.v 183 → ¬ m.v 158 = m.v 175 → ¬ m.v 159 = m.v 174 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 5, 6, 7]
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

theorem c7335 (m : Model) : ¬ m.v 167 = m.v 375 → ¬ m.v 175 = m.v 311 → ¬ m.v 183 = m.v 303 → ¬ m.v 166 = m.v 375 → ¬ m.v 174 = m.v 311 → ¬ m.v 183 = m.v 302 → ¬ m.v 165 = m.v 375 → ¬ m.v 174 = m.v 303 → ¬ m.v 175 = m.v 302 → ¬ m.v 165 = m.v 311 → ¬ m.v 166 = m.v 303 → ¬ m.v 167 = m.v 302 → ¬ m.v 165 = m.v 183 → ¬ m.v 166 = m.v 175 → ¬ m.v 167 = m.v 174 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 4, 5, 6, 7]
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

theorem c7336 (m : Model) : ¬ m.v 231 = m.v 375 → ¬ m.v 239 = m.v 311 → ¬ m.v 247 = m.v 303 → ¬ m.v 230 = m.v 375 → ¬ m.v 238 = m.v 311 → ¬ m.v 247 = m.v 302 → ¬ m.v 229 = m.v 375 → ¬ m.v 238 = m.v 303 → ¬ m.v 239 = m.v 302 → ¬ m.v 229 = m.v 311 → ¬ m.v 230 = m.v 303 → ¬ m.v 231 = m.v 302 → ¬ m.v 229 = m.v 247 → ¬ m.v 230 = m.v 239 → ¬ m.v 231 = m.v 238 → False := by
  intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![3, 4, 5, 6, 7]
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
