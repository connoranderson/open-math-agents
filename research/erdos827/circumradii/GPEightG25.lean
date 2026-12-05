import GPEightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c8994 (m : Model) : ¬ m.q 101 = 1 → ¬ m.q 102 = 1 → ¬ m.q 110 = 1 → ¬ m.q 302 = 1 → ¬ m.q 814 = 1 → ¬ m.v 14 = m.v 302 → ¬ m.v 38 = m.v 110 → ¬ m.v 46 = m.v 102 → ¬ m.v 13 = m.v 302 → ¬ m.v 37 = m.v 110 → ¬ m.v 46 = m.v 101 → ¬ m.v 12 = m.v 302 → ¬ m.v 37 = m.v 102 → ¬ m.v 38 = m.v 101 → ¬ m.v 12 = m.v 110 → ¬ m.v 13 = m.v 102 → ¬ m.v 14 = m.v 101 → ¬ m.v 12 = m.v 46 → ¬ m.v 13 = m.v 38 → ¬ m.v 14 = m.v 37 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c8995 (m : Model) : ¬ m.q 101 = 1 → ¬ m.q 103 = 1 → ¬ m.q 111 = 1 → ¬ m.q 303 = 1 → ¬ m.q 815 = 1 → ¬ m.v 15 = m.v 303 → ¬ m.v 39 = m.v 111 → ¬ m.v 47 = m.v 103 → ¬ m.v 13 = m.v 303 → ¬ m.v 37 = m.v 111 → ¬ m.v 47 = m.v 101 → ¬ m.v 12 = m.v 303 → ¬ m.v 37 = m.v 103 → ¬ m.v 39 = m.v 101 → ¬ m.v 12 = m.v 111 → ¬ m.v 13 = m.v 103 → ¬ m.v 15 = m.v 101 → ¬ m.v 12 = m.v 47 → ¬ m.v 13 = m.v 39 → ¬ m.v 15 = m.v 37 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 1, 4, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c8998 (m : Model) : ¬ m.q 156 = 1 → ¬ m.q 157 = 1 → ¬ m.q 165 = 1 → ¬ m.q 229 = 1 → ¬ m.q 1253 = 1 → ¬ m.v 21 = m.v 229 → ¬ m.v 29 = m.v 165 → ¬ m.v 37 = m.v 157 → ¬ m.v 20 = m.v 229 → ¬ m.v 28 = m.v 165 → ¬ m.v 37 = m.v 156 → ¬ m.v 19 = m.v 229 → ¬ m.v 28 = m.v 157 → ¬ m.v 29 = m.v 156 → ¬ m.v 19 = m.v 165 → ¬ m.v 20 = m.v 157 → ¬ m.v 21 = m.v 156 → ¬ m.v 19 = m.v 37 → ¬ m.v 20 = m.v 29 → ¬ m.v 21 = m.v 28 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c8999 (m : Model) : ¬ m.q 156 = 1 → ¬ m.q 158 = 1 → ¬ m.q 166 = 1 → ¬ m.q 230 = 1 → ¬ m.q 1254 = 1 → ¬ m.v 22 = m.v 230 → ¬ m.v 30 = m.v 166 → ¬ m.v 38 = m.v 158 → ¬ m.v 20 = m.v 230 → ¬ m.v 28 = m.v 166 → ¬ m.v 38 = m.v 156 → ¬ m.v 19 = m.v 230 → ¬ m.v 28 = m.v 158 → ¬ m.v 30 = m.v 156 → ¬ m.v 19 = m.v 166 → ¬ m.v 20 = m.v 158 → ¬ m.v 22 = m.v 156 → ¬ m.v 19 = m.v 38 → ¬ m.v 20 = m.v 30 → ¬ m.v 22 = m.v 28 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9000 (m : Model) : ¬ m.q 156 = 1 → ¬ m.q 159 = 1 → ¬ m.q 167 = 1 → ¬ m.q 231 = 1 → ¬ m.q 1255 = 1 → ¬ m.v 23 = m.v 231 → ¬ m.v 31 = m.v 167 → ¬ m.v 39 = m.v 159 → ¬ m.v 20 = m.v 231 → ¬ m.v 28 = m.v 167 → ¬ m.v 39 = m.v 156 → ¬ m.v 19 = m.v 231 → ¬ m.v 28 = m.v 159 → ¬ m.v 31 = m.v 156 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 159 → ¬ m.v 23 = m.v 156 → ¬ m.v 19 = m.v 39 → ¬ m.v 20 = m.v 31 → ¬ m.v 23 = m.v 28 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 4, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9001 (m : Model) : ¬ m.q 157 = 1 → ¬ m.q 158 = 1 → ¬ m.q 174 = 1 → ¬ m.q 238 = 1 → ¬ m.q 1262 = 1 → ¬ m.v 22 = m.v 238 → ¬ m.v 30 = m.v 174 → ¬ m.v 46 = m.v 158 → ¬ m.v 21 = m.v 238 → ¬ m.v 29 = m.v 174 → ¬ m.v 46 = m.v 157 → ¬ m.v 19 = m.v 238 → ¬ m.v 29 = m.v 158 → ¬ m.v 30 = m.v 157 → ¬ m.v 19 = m.v 174 → ¬ m.v 21 = m.v 158 → ¬ m.v 22 = m.v 157 → ¬ m.v 19 = m.v 46 → ¬ m.v 21 = m.v 30 → ¬ m.v 22 = m.v 29 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9002 (m : Model) : ¬ m.q 157 = 1 → ¬ m.q 159 = 1 → ¬ m.q 175 = 1 → ¬ m.q 239 = 1 → ¬ m.q 1263 = 1 → ¬ m.v 23 = m.v 239 → ¬ m.v 31 = m.v 175 → ¬ m.v 47 = m.v 159 → ¬ m.v 21 = m.v 239 → ¬ m.v 29 = m.v 175 → ¬ m.v 47 = m.v 157 → ¬ m.v 19 = m.v 239 → ¬ m.v 29 = m.v 159 → ¬ m.v 31 = m.v 157 → ¬ m.v 19 = m.v 175 → ¬ m.v 21 = m.v 159 → ¬ m.v 23 = m.v 157 → ¬ m.v 19 = m.v 47 → ¬ m.v 21 = m.v 31 → ¬ m.v 23 = m.v 29 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9003 (m : Model) : ¬ m.q 158 = 1 → ¬ m.q 159 = 1 → ¬ m.q 183 = 1 → ¬ m.q 247 = 1 → ¬ m.q 1271 = 1 → ¬ m.v 23 = m.v 247 → ¬ m.v 31 = m.v 183 → ¬ m.v 55 = m.v 159 → ¬ m.v 22 = m.v 247 → ¬ m.v 30 = m.v 183 → ¬ m.v 55 = m.v 158 → ¬ m.v 19 = m.v 247 → ¬ m.v 30 = m.v 159 → ¬ m.v 31 = m.v 158 → ¬ m.v 19 = m.v 183 → ¬ m.v 22 = m.v 159 → ¬ m.v 23 = m.v 158 → ¬ m.v 19 = m.v 55 → ¬ m.v 22 = m.v 31 → ¬ m.v 23 = m.v 30 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 3, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9004 (m : Model) : ¬ m.q 165 = 1 → ¬ m.q 166 = 1 → ¬ m.q 174 = 1 → ¬ m.q 302 = 1 → ¬ m.q 1326 = 1 → ¬ m.v 22 = m.v 302 → ¬ m.v 38 = m.v 174 → ¬ m.v 46 = m.v 166 → ¬ m.v 21 = m.v 302 → ¬ m.v 37 = m.v 174 → ¬ m.v 46 = m.v 165 → ¬ m.v 20 = m.v 302 → ¬ m.v 37 = m.v 166 → ¬ m.v 38 = m.v 165 → ¬ m.v 20 = m.v 174 → ¬ m.v 21 = m.v 166 → ¬ m.v 22 = m.v 165 → ¬ m.v 20 = m.v 46 → ¬ m.v 21 = m.v 38 → ¬ m.v 22 = m.v 37 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9005 (m : Model) : ¬ m.q 165 = 1 → ¬ m.q 167 = 1 → ¬ m.q 175 = 1 → ¬ m.q 303 = 1 → ¬ m.q 1327 = 1 → ¬ m.v 23 = m.v 303 → ¬ m.v 39 = m.v 175 → ¬ m.v 47 = m.v 167 → ¬ m.v 21 = m.v 303 → ¬ m.v 37 = m.v 175 → ¬ m.v 47 = m.v 165 → ¬ m.v 20 = m.v 303 → ¬ m.v 37 = m.v 167 → ¬ m.v 39 = m.v 165 → ¬ m.v 20 = m.v 175 → ¬ m.v 21 = m.v 167 → ¬ m.v 23 = m.v 165 → ¬ m.v 20 = m.v 47 → ¬ m.v 21 = m.v 39 → ¬ m.v 23 = m.v 37 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 4, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9006 (m : Model) : ¬ m.q 166 = 1 → ¬ m.q 167 = 1 → ¬ m.q 183 = 1 → ¬ m.q 311 = 1 → ¬ m.q 1335 = 1 → ¬ m.v 23 = m.v 311 → ¬ m.v 39 = m.v 183 → ¬ m.v 55 = m.v 167 → ¬ m.v 22 = m.v 311 → ¬ m.v 38 = m.v 183 → ¬ m.v 55 = m.v 166 → ¬ m.v 20 = m.v 311 → ¬ m.v 38 = m.v 167 → ¬ m.v 39 = m.v 166 → ¬ m.v 20 = m.v 183 → ¬ m.v 22 = m.v 167 → ¬ m.v 23 = m.v 166 → ¬ m.v 20 = m.v 55 → ¬ m.v 22 = m.v 39 → ¬ m.v 23 = m.v 38 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 4, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9007 (m : Model) : ¬ m.q 174 = 1 → ¬ m.q 175 = 1 → ¬ m.q 183 = 1 → ¬ m.q 375 = 1 → ¬ m.q 1399 = 1 → ¬ m.v 23 = m.v 375 → ¬ m.v 47 = m.v 183 → ¬ m.v 55 = m.v 175 → ¬ m.v 22 = m.v 375 → ¬ m.v 46 = m.v 183 → ¬ m.v 55 = m.v 174 → ¬ m.v 21 = m.v 375 → ¬ m.v 46 = m.v 175 → ¬ m.v 47 = m.v 174 → ¬ m.v 21 = m.v 183 → ¬ m.v 22 = m.v 175 → ¬ m.v 23 = m.v 174 → ¬ m.v 21 = m.v 55 → ¬ m.v 22 = m.v 47 → ¬ m.v 23 = m.v 46 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 2, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9008 (m : Model) : ¬ m.q 229 = 1 → ¬ m.q 230 = 1 → ¬ m.q 238 = 1 → ¬ m.q 302 = 1 → ¬ m.q 1838 = 1 → ¬ m.v 30 = m.v 302 → ¬ m.v 38 = m.v 238 → ¬ m.v 46 = m.v 230 → ¬ m.v 29 = m.v 302 → ¬ m.v 37 = m.v 238 → ¬ m.v 46 = m.v 229 → ¬ m.v 28 = m.v 302 → ¬ m.v 37 = m.v 230 → ¬ m.v 38 = m.v 229 → ¬ m.v 28 = m.v 238 → ¬ m.v 29 = m.v 230 → ¬ m.v 30 = m.v 229 → ¬ m.v 28 = m.v 46 → ¬ m.v 29 = m.v 38 → ¬ m.v 30 = m.v 37 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9009 (m : Model) : ¬ m.q 229 = 1 → ¬ m.q 231 = 1 → ¬ m.q 239 = 1 → ¬ m.q 303 = 1 → ¬ m.q 1839 = 1 → ¬ m.v 31 = m.v 303 → ¬ m.v 39 = m.v 239 → ¬ m.v 47 = m.v 231 → ¬ m.v 29 = m.v 303 → ¬ m.v 37 = m.v 239 → ¬ m.v 47 = m.v 229 → ¬ m.v 28 = m.v 303 → ¬ m.v 37 = m.v 231 → ¬ m.v 39 = m.v 229 → ¬ m.v 28 = m.v 239 → ¬ m.v 29 = m.v 231 → ¬ m.v 31 = m.v 229 → ¬ m.v 28 = m.v 47 → ¬ m.v 29 = m.v 39 → ¬ m.v 31 = m.v 37 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 4, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9010 (m : Model) : ¬ m.q 230 = 1 → ¬ m.q 231 = 1 → ¬ m.q 247 = 1 → ¬ m.q 311 = 1 → ¬ m.q 1847 = 1 → ¬ m.v 31 = m.v 311 → ¬ m.v 39 = m.v 247 → ¬ m.v 55 = m.v 231 → ¬ m.v 30 = m.v 311 → ¬ m.v 38 = m.v 247 → ¬ m.v 55 = m.v 230 → ¬ m.v 28 = m.v 311 → ¬ m.v 38 = m.v 231 → ¬ m.v 39 = m.v 230 → ¬ m.v 28 = m.v 247 → ¬ m.v 30 = m.v 231 → ¬ m.v 31 = m.v 230 → ¬ m.v 28 = m.v 55 → ¬ m.v 30 = m.v 39 → ¬ m.v 31 = m.v 38 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 4, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9011 (m : Model) : ¬ m.q 238 = 1 → ¬ m.q 239 = 1 → ¬ m.q 247 = 1 → ¬ m.q 375 = 1 → ¬ m.q 1911 = 1 → ¬ m.v 31 = m.v 375 → ¬ m.v 47 = m.v 247 → ¬ m.v 55 = m.v 239 → ¬ m.v 30 = m.v 375 → ¬ m.v 46 = m.v 247 → ¬ m.v 55 = m.v 238 → ¬ m.v 29 = m.v 375 → ¬ m.v 46 = m.v 239 → ¬ m.v 47 = m.v 238 → ¬ m.v 29 = m.v 247 → ¬ m.v 30 = m.v 239 → ¬ m.v 31 = m.v 238 → ¬ m.v 29 = m.v 55 → ¬ m.v 30 = m.v 47 → ¬ m.v 31 = m.v 46 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 3, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9012 (m : Model) : ¬ m.q 302 = 1 → ¬ m.q 303 = 1 → ¬ m.q 311 = 1 → ¬ m.q 375 = 1 → ¬ m.q 2423 = 1 → ¬ m.v 39 = m.v 375 → ¬ m.v 47 = m.v 311 → ¬ m.v 55 = m.v 303 → ¬ m.v 38 = m.v 375 → ¬ m.v 46 = m.v 311 → ¬ m.v 55 = m.v 302 → ¬ m.v 37 = m.v 375 → ¬ m.v 46 = m.v 303 → ¬ m.v 47 = m.v 302 → ¬ m.v 37 = m.v 311 → ¬ m.v 38 = m.v 303 → ¬ m.v 39 = m.v 302 → ¬ m.v 37 = m.v 55 → ¬ m.v 38 = m.v 47 → ¬ m.v 39 = m.v 46 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![0, 4, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9013 (m : Model) : ¬ m.q 668 = 1 → ¬ m.q 669 = 1 → ¬ m.q 677 = 1 → ¬ m.q 741 = 1 → ¬ m.q 1253 = 1 → ¬ m.v 85 = m.v 229 → ¬ m.v 93 = m.v 165 → ¬ m.v 101 = m.v 157 → ¬ m.v 84 = m.v 229 → ¬ m.v 92 = m.v 165 → ¬ m.v 101 = m.v 156 → ¬ m.v 83 = m.v 229 → ¬ m.v 92 = m.v 157 → ¬ m.v 93 = m.v 156 → ¬ m.v 83 = m.v 165 → ¬ m.v 84 = m.v 157 → ¬ m.v 85 = m.v 156 → ¬ m.v 83 = m.v 101 → ¬ m.v 84 = m.v 93 → ¬ m.v 85 = m.v 92 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 4, 5]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9014 (m : Model) : ¬ m.q 668 = 1 → ¬ m.q 670 = 1 → ¬ m.q 678 = 1 → ¬ m.q 742 = 1 → ¬ m.q 1254 = 1 → ¬ m.v 86 = m.v 230 → ¬ m.v 94 = m.v 166 → ¬ m.v 102 = m.v 158 → ¬ m.v 84 = m.v 230 → ¬ m.v 92 = m.v 166 → ¬ m.v 102 = m.v 156 → ¬ m.v 83 = m.v 230 → ¬ m.v 92 = m.v 158 → ¬ m.v 94 = m.v 156 → ¬ m.v 83 = m.v 166 → ¬ m.v 84 = m.v 158 → ¬ m.v 86 = m.v 156 → ¬ m.v 83 = m.v 102 → ¬ m.v 84 = m.v 94 → ¬ m.v 86 = m.v 92 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 4, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9015 (m : Model) : ¬ m.q 668 = 1 → ¬ m.q 671 = 1 → ¬ m.q 679 = 1 → ¬ m.q 743 = 1 → ¬ m.q 1255 = 1 → ¬ m.v 87 = m.v 231 → ¬ m.v 95 = m.v 167 → ¬ m.v 103 = m.v 159 → ¬ m.v 84 = m.v 231 → ¬ m.v 92 = m.v 167 → ¬ m.v 103 = m.v 156 → ¬ m.v 83 = m.v 231 → ¬ m.v 92 = m.v 159 → ¬ m.v 95 = m.v 156 → ¬ m.v 83 = m.v 167 → ¬ m.v 84 = m.v 159 → ¬ m.v 87 = m.v 156 → ¬ m.v 83 = m.v 103 → ¬ m.v 84 = m.v 95 → ¬ m.v 87 = m.v 92 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 4, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9017 (m : Model) : ¬ m.q 669 = 1 → ¬ m.q 671 = 1 → ¬ m.q 687 = 1 → ¬ m.q 751 = 1 → ¬ m.q 1263 = 1 → ¬ m.v 87 = m.v 239 → ¬ m.v 95 = m.v 175 → ¬ m.v 111 = m.v 159 → ¬ m.v 85 = m.v 239 → ¬ m.v 93 = m.v 175 → ¬ m.v 111 = m.v 157 → ¬ m.v 83 = m.v 239 → ¬ m.v 93 = m.v 159 → ¬ m.v 95 = m.v 157 → ¬ m.v 83 = m.v 175 → ¬ m.v 85 = m.v 159 → ¬ m.v 87 = m.v 157 → ¬ m.v 83 = m.v 111 → ¬ m.v 85 = m.v 95 → ¬ m.v 87 = m.v 93 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9018 (m : Model) : ¬ m.q 670 = 1 → ¬ m.q 671 = 1 → ¬ m.q 695 = 1 → ¬ m.q 759 = 1 → ¬ m.q 1271 = 1 → ¬ m.v 87 = m.v 247 → ¬ m.v 95 = m.v 183 → ¬ m.v 119 = m.v 159 → ¬ m.v 86 = m.v 247 → ¬ m.v 94 = m.v 183 → ¬ m.v 119 = m.v 158 → ¬ m.v 83 = m.v 247 → ¬ m.v 94 = m.v 159 → ¬ m.v 95 = m.v 158 → ¬ m.v 83 = m.v 183 → ¬ m.v 86 = m.v 159 → ¬ m.v 87 = m.v 158 → ¬ m.v 83 = m.v 119 → ¬ m.v 86 = m.v 95 → ¬ m.v 87 = m.v 94 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 3, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9021 (m : Model) : ¬ m.q 678 = 1 → ¬ m.q 679 = 1 → ¬ m.q 695 = 1 → ¬ m.q 823 = 1 → ¬ m.q 1335 = 1 → ¬ m.v 87 = m.v 311 → ¬ m.v 103 = m.v 183 → ¬ m.v 119 = m.v 167 → ¬ m.v 86 = m.v 311 → ¬ m.v 102 = m.v 183 → ¬ m.v 119 = m.v 166 → ¬ m.v 84 = m.v 311 → ¬ m.v 102 = m.v 167 → ¬ m.v 103 = m.v 166 → ¬ m.v 84 = m.v 183 → ¬ m.v 86 = m.v 167 → ¬ m.v 87 = m.v 166 → ¬ m.v 84 = m.v 119 → ¬ m.v 86 = m.v 103 → ¬ m.v 87 = m.v 102 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 4, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9022 (m : Model) : ¬ m.q 686 = 1 → ¬ m.q 687 = 1 → ¬ m.q 695 = 1 → ¬ m.q 887 = 1 → ¬ m.q 1399 = 1 → ¬ m.v 87 = m.v 375 → ¬ m.v 111 = m.v 183 → ¬ m.v 119 = m.v 175 → ¬ m.v 86 = m.v 375 → ¬ m.v 110 = m.v 183 → ¬ m.v 119 = m.v 174 → ¬ m.v 85 = m.v 375 → ¬ m.v 110 = m.v 175 → ¬ m.v 111 = m.v 174 → ¬ m.v 85 = m.v 183 → ¬ m.v 86 = m.v 175 → ¬ m.v 87 = m.v 174 → ¬ m.v 85 = m.v 119 → ¬ m.v 86 = m.v 111 → ¬ m.v 87 = m.v 110 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 2, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9023 (m : Model) : ¬ m.q 741 = 1 → ¬ m.q 742 = 1 → ¬ m.q 750 = 1 → ¬ m.q 814 = 1 → ¬ m.q 1838 = 1 → ¬ m.v 94 = m.v 302 → ¬ m.v 102 = m.v 238 → ¬ m.v 110 = m.v 230 → ¬ m.v 93 = m.v 302 → ¬ m.v 101 = m.v 238 → ¬ m.v 110 = m.v 229 → ¬ m.v 92 = m.v 302 → ¬ m.v 101 = m.v 230 → ¬ m.v 102 = m.v 229 → ¬ m.v 92 = m.v 238 → ¬ m.v 93 = m.v 230 → ¬ m.v 94 = m.v 229 → ¬ m.v 92 = m.v 110 → ¬ m.v 93 = m.v 102 → ¬ m.v 94 = m.v 101 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9024 (m : Model) : ¬ m.q 741 = 1 → ¬ m.q 743 = 1 → ¬ m.q 751 = 1 → ¬ m.q 815 = 1 → ¬ m.q 1839 = 1 → ¬ m.v 95 = m.v 303 → ¬ m.v 103 = m.v 239 → ¬ m.v 111 = m.v 231 → ¬ m.v 93 = m.v 303 → ¬ m.v 101 = m.v 239 → ¬ m.v 111 = m.v 229 → ¬ m.v 92 = m.v 303 → ¬ m.v 101 = m.v 231 → ¬ m.v 103 = m.v 229 → ¬ m.v 92 = m.v 239 → ¬ m.v 93 = m.v 231 → ¬ m.v 95 = m.v 229 → ¬ m.v 92 = m.v 111 → ¬ m.v 93 = m.v 103 → ¬ m.v 95 = m.v 101 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 4, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9025 (m : Model) : ¬ m.q 742 = 1 → ¬ m.q 743 = 1 → ¬ m.q 759 = 1 → ¬ m.q 823 = 1 → ¬ m.q 1847 = 1 → ¬ m.v 95 = m.v 311 → ¬ m.v 103 = m.v 247 → ¬ m.v 119 = m.v 231 → ¬ m.v 94 = m.v 311 → ¬ m.v 102 = m.v 247 → ¬ m.v 119 = m.v 230 → ¬ m.v 92 = m.v 311 → ¬ m.v 102 = m.v 231 → ¬ m.v 103 = m.v 230 → ¬ m.v 92 = m.v 247 → ¬ m.v 94 = m.v 231 → ¬ m.v 95 = m.v 230 → ¬ m.v 92 = m.v 119 → ¬ m.v 94 = m.v 103 → ¬ m.v 95 = m.v 102 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 4, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9026 (m : Model) : ¬ m.q 750 = 1 → ¬ m.q 751 = 1 → ¬ m.q 759 = 1 → ¬ m.q 887 = 1 → ¬ m.q 1911 = 1 → ¬ m.v 95 = m.v 375 → ¬ m.v 111 = m.v 247 → ¬ m.v 119 = m.v 239 → ¬ m.v 94 = m.v 375 → ¬ m.v 110 = m.v 247 → ¬ m.v 119 = m.v 238 → ¬ m.v 93 = m.v 375 → ¬ m.v 110 = m.v 239 → ¬ m.v 111 = m.v 238 → ¬ m.v 93 = m.v 247 → ¬ m.v 94 = m.v 239 → ¬ m.v 95 = m.v 238 → ¬ m.v 93 = m.v 119 → ¬ m.v 94 = m.v 111 → ¬ m.v 95 = m.v 110 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 3, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9027 (m : Model) : ¬ m.q 814 = 1 → ¬ m.q 815 = 1 → ¬ m.q 823 = 1 → ¬ m.q 887 = 1 → ¬ m.q 2423 = 1 → ¬ m.v 103 = m.v 375 → ¬ m.v 111 = m.v 311 → ¬ m.v 119 = m.v 303 → ¬ m.v 102 = m.v 375 → ¬ m.v 110 = m.v 311 → ¬ m.v 119 = m.v 302 → ¬ m.v 101 = m.v 375 → ¬ m.v 110 = m.v 303 → ¬ m.v 111 = m.v 302 → ¬ m.v 101 = m.v 311 → ¬ m.v 102 = m.v 303 → ¬ m.v 103 = m.v 302 → ¬ m.v 101 = m.v 119 → ¬ m.v 102 = m.v 111 → ¬ m.v 103 = m.v 110 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![1, 4, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9028 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.q 1254 = 1 → ¬ m.q 1262 = 1 → ¬ m.q 1326 = 1 → ¬ m.q 1838 = 1 → ¬ m.v 158 = m.v 302 → ¬ m.v 166 = m.v 238 → ¬ m.v 174 = m.v 230 → ¬ m.v 157 = m.v 302 → ¬ m.v 165 = m.v 238 → ¬ m.v 174 = m.v 229 → ¬ m.v 156 = m.v 302 → ¬ m.v 165 = m.v 230 → ¬ m.v 166 = m.v 229 → ¬ m.v 156 = m.v 238 → ¬ m.v 157 = m.v 230 → ¬ m.v 158 = m.v 229 → ¬ m.v 156 = m.v 174 → ¬ m.v 157 = m.v 166 → ¬ m.v 158 = m.v 165 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9029 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.q 1255 = 1 → ¬ m.q 1263 = 1 → ¬ m.q 1327 = 1 → ¬ m.q 1839 = 1 → ¬ m.v 159 = m.v 303 → ¬ m.v 167 = m.v 239 → ¬ m.v 175 = m.v 231 → ¬ m.v 157 = m.v 303 → ¬ m.v 165 = m.v 239 → ¬ m.v 175 = m.v 229 → ¬ m.v 156 = m.v 303 → ¬ m.v 165 = m.v 231 → ¬ m.v 167 = m.v 229 → ¬ m.v 156 = m.v 239 → ¬ m.v 157 = m.v 231 → ¬ m.v 159 = m.v 229 → ¬ m.v 156 = m.v 175 → ¬ m.v 157 = m.v 167 → ¬ m.v 159 = m.v 165 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 4, 5, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9030 (m : Model) : ¬ m.q 1254 = 1 → ¬ m.q 1255 = 1 → ¬ m.q 1271 = 1 → ¬ m.q 1335 = 1 → ¬ m.q 1847 = 1 → ¬ m.v 159 = m.v 311 → ¬ m.v 167 = m.v 247 → ¬ m.v 183 = m.v 231 → ¬ m.v 158 = m.v 311 → ¬ m.v 166 = m.v 247 → ¬ m.v 183 = m.v 230 → ¬ m.v 156 = m.v 311 → ¬ m.v 166 = m.v 231 → ¬ m.v 167 = m.v 230 → ¬ m.v 156 = m.v 247 → ¬ m.v 158 = m.v 231 → ¬ m.v 159 = m.v 230 → ¬ m.v 156 = m.v 183 → ¬ m.v 158 = m.v 167 → ¬ m.v 159 = m.v 166 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 4, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9031 (m : Model) : ¬ m.q 1262 = 1 → ¬ m.q 1263 = 1 → ¬ m.q 1271 = 1 → ¬ m.q 1399 = 1 → ¬ m.q 1911 = 1 → ¬ m.v 159 = m.v 375 → ¬ m.v 175 = m.v 247 → ¬ m.v 183 = m.v 239 → ¬ m.v 158 = m.v 375 → ¬ m.v 174 = m.v 247 → ¬ m.v 183 = m.v 238 → ¬ m.v 157 = m.v 375 → ¬ m.v 174 = m.v 239 → ¬ m.v 175 = m.v 238 → ¬ m.v 157 = m.v 247 → ¬ m.v 158 = m.v 239 → ¬ m.v 159 = m.v 238 → ¬ m.v 157 = m.v 183 → ¬ m.v 158 = m.v 175 → ¬ m.v 159 = m.v 174 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 3, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9032 (m : Model) : ¬ m.q 1326 = 1 → ¬ m.q 1327 = 1 → ¬ m.q 1335 = 1 → ¬ m.q 1399 = 1 → ¬ m.q 2423 = 1 → ¬ m.v 167 = m.v 375 → ¬ m.v 175 = m.v 311 → ¬ m.v 183 = m.v 303 → ¬ m.v 166 = m.v 375 → ¬ m.v 174 = m.v 311 → ¬ m.v 183 = m.v 302 → ¬ m.v 165 = m.v 375 → ¬ m.v 174 = m.v 303 → ¬ m.v 175 = m.v 302 → ¬ m.v 165 = m.v 311 → ¬ m.v 166 = m.v 303 → ¬ m.v 167 = m.v 302 → ¬ m.v 165 = m.v 183 → ¬ m.v 166 = m.v 175 → ¬ m.v 167 = m.v 174 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![2, 4, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

theorem c9033 (m : Model) : ¬ m.q 1838 = 1 → ¬ m.q 1839 = 1 → ¬ m.q 1847 = 1 → ¬ m.q 1911 = 1 → ¬ m.q 2423 = 1 → ¬ m.v 231 = m.v 375 → ¬ m.v 239 = m.v 311 → ¬ m.v 247 = m.v 303 → ¬ m.v 230 = m.v 375 → ¬ m.v 238 = m.v 311 → ¬ m.v 247 = m.v 302 → ¬ m.v 229 = m.v 375 → ¬ m.v 238 = m.v 303 → ¬ m.v 239 = m.v 302 → ¬ m.v 229 = m.v 311 → ¬ m.v 230 = m.v 303 → ¬ m.v 231 = m.v 302 → ¬ m.v 229 = m.v 247 → ¬ m.v 230 = m.v 239 → ¬ m.v 231 = m.v 238 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 8 := ![3, 4, 5, 6, 7]
  have hv : StrictMono v := by decide
  have hbad : ¬ FiveGood (m.x ∘ v) := fun good => m.bad ⟨v, hv.injective, good⟩
  have nu : Nonunit (m.x ∘ v) := nonunit_five z0 z1 z2 z3 z4
  rcases five_collision (m.x ∘ v) (fun i => m.hp (v i)) (m.ord.comp hv) nu hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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


end RectangularCircumradii.Signed.GPEight
