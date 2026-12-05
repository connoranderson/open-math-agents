import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c21849 (m : Model) : ¬ m.q 194 = 1 → ¬ m.q 195 = 1 → ¬ m.q 213 = 1 → ¬ m.q 294 = 1 → ¬ m.q 1752 = 1 → ¬ m.v 24 = m.v 294 → ¬ m.v 33 = m.v 213 → ¬ m.v 51 = m.v 195 → ¬ m.v 23 = m.v 294 → ¬ m.v 32 = m.v 213 → ¬ m.v 51 = m.v 194 → ¬ m.v 21 = m.v 294 → ¬ m.v 32 = m.v 195 → ¬ m.v 33 = m.v 194 → ¬ m.v 21 = m.v 213 → ¬ m.v 23 = m.v 195 → ¬ m.v 24 = m.v 194 → ¬ m.v 21 = m.v 51 → ¬ m.v 23 = m.v 33 → ¬ m.v 24 = m.v 32 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 5, 6]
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

theorem c21850 (m : Model) : ¬ m.q 194 = 1 → ¬ m.q 196 = 1 → ¬ m.q 214 = 1 → ¬ m.q 295 = 1 → ¬ m.q 1753 = 1 → ¬ m.v 25 = m.v 295 → ¬ m.v 34 = m.v 214 → ¬ m.v 52 = m.v 196 → ¬ m.v 23 = m.v 295 → ¬ m.v 32 = m.v 214 → ¬ m.v 52 = m.v 194 → ¬ m.v 21 = m.v 295 → ¬ m.v 32 = m.v 196 → ¬ m.v 34 = m.v 194 → ¬ m.v 21 = m.v 214 → ¬ m.v 23 = m.v 196 → ¬ m.v 25 = m.v 194 → ¬ m.v 21 = m.v 52 → ¬ m.v 23 = m.v 34 → ¬ m.v 25 = m.v 32 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 5, 7]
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

theorem c21851 (m : Model) : ¬ m.q 194 = 1 → ¬ m.q 197 = 1 → ¬ m.q 215 = 1 → ¬ m.q 296 = 1 → ¬ m.q 1754 = 1 → ¬ m.v 26 = m.v 296 → ¬ m.v 35 = m.v 215 → ¬ m.v 53 = m.v 197 → ¬ m.v 23 = m.v 296 → ¬ m.v 32 = m.v 215 → ¬ m.v 53 = m.v 194 → ¬ m.v 21 = m.v 296 → ¬ m.v 32 = m.v 197 → ¬ m.v 35 = m.v 194 → ¬ m.v 21 = m.v 215 → ¬ m.v 23 = m.v 197 → ¬ m.v 26 = m.v 194 → ¬ m.v 21 = m.v 53 → ¬ m.v 23 = m.v 35 → ¬ m.v 26 = m.v 32 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 3, 5, 8]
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

theorem c21855 (m : Model) : ¬ m.q 203 = 1 → ¬ m.q 204 = 1 → ¬ m.q 213 = 1 → ¬ m.q 375 = 1 → ¬ m.q 1833 = 1 → ¬ m.v 24 = m.v 375 → ¬ m.v 42 = m.v 213 → ¬ m.v 51 = m.v 204 → ¬ m.v 23 = m.v 375 → ¬ m.v 41 = m.v 213 → ¬ m.v 51 = m.v 203 → ¬ m.v 22 = m.v 375 → ¬ m.v 41 = m.v 204 → ¬ m.v 42 = m.v 203 → ¬ m.v 22 = m.v 213 → ¬ m.v 23 = m.v 204 → ¬ m.v 24 = m.v 203 → ¬ m.v 22 = m.v 51 → ¬ m.v 23 = m.v 42 → ¬ m.v 24 = m.v 41 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 2, 4, 5, 6]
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

theorem c21865 (m : Model) : ¬ m.q 284 = 1 → ¬ m.q 285 = 1 → ¬ m.q 294 = 1 → ¬ m.q 375 = 1 → ¬ m.q 2562 = 1 → ¬ m.v 33 = m.v 375 → ¬ m.v 42 = m.v 294 → ¬ m.v 51 = m.v 285 → ¬ m.v 32 = m.v 375 → ¬ m.v 41 = m.v 294 → ¬ m.v 51 = m.v 284 → ¬ m.v 31 = m.v 375 → ¬ m.v 41 = m.v 285 → ¬ m.v 42 = m.v 284 → ¬ m.v 31 = m.v 294 → ¬ m.v 32 = m.v 285 → ¬ m.v 33 = m.v 284 → ¬ m.v 31 = m.v 51 → ¬ m.v 32 = m.v 42 → ¬ m.v 33 = m.v 41 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 3, 4, 5, 6]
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

theorem c21866 (m : Model) : ¬ m.q 284 = 1 → ¬ m.q 286 = 1 → ¬ m.q 295 = 1 → ¬ m.q 376 = 1 → ¬ m.q 2563 = 1 → ¬ m.v 34 = m.v 376 → ¬ m.v 43 = m.v 295 → ¬ m.v 52 = m.v 286 → ¬ m.v 32 = m.v 376 → ¬ m.v 41 = m.v 295 → ¬ m.v 52 = m.v 284 → ¬ m.v 31 = m.v 376 → ¬ m.v 41 = m.v 286 → ¬ m.v 43 = m.v 284 → ¬ m.v 31 = m.v 295 → ¬ m.v 32 = m.v 286 → ¬ m.v 34 = m.v 284 → ¬ m.v 31 = m.v 52 → ¬ m.v 32 = m.v 43 → ¬ m.v 34 = m.v 41 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 3, 4, 5, 7]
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

theorem c21867 (m : Model) : ¬ m.q 284 = 1 → ¬ m.q 287 = 1 → ¬ m.q 296 = 1 → ¬ m.q 377 = 1 → ¬ m.q 2564 = 1 → ¬ m.v 35 = m.v 377 → ¬ m.v 44 = m.v 296 → ¬ m.v 53 = m.v 287 → ¬ m.v 32 = m.v 377 → ¬ m.v 41 = m.v 296 → ¬ m.v 53 = m.v 284 → ¬ m.v 31 = m.v 377 → ¬ m.v 41 = m.v 287 → ¬ m.v 44 = m.v 284 → ¬ m.v 31 = m.v 296 → ¬ m.v 32 = m.v 287 → ¬ m.v 35 = m.v 284 → ¬ m.v 31 = m.v 53 → ¬ m.v 32 = m.v 44 → ¬ m.v 35 = m.v 41 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![0, 3, 4, 5, 8]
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

theorem c21880 (m : Model) : ¬ m.q 922 = 1 → ¬ m.q 923 = 1 → ¬ m.q 932 = 1 → ¬ m.q 1013 = 1 → ¬ m.q 1742 = 1 → ¬ m.v 104 = m.v 284 → ¬ m.v 113 = m.v 203 → ¬ m.v 122 = m.v 194 → ¬ m.v 103 = m.v 284 → ¬ m.v 112 = m.v 203 → ¬ m.v 122 = m.v 193 → ¬ m.v 102 = m.v 284 → ¬ m.v 112 = m.v 194 → ¬ m.v 113 = m.v 193 → ¬ m.v 102 = m.v 203 → ¬ m.v 103 = m.v 194 → ¬ m.v 104 = m.v 193 → ¬ m.v 102 = m.v 122 → ¬ m.v 103 = m.v 113 → ¬ m.v 104 = m.v 112 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 2, 3, 4, 5]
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

theorem c21881 (m : Model) : ¬ m.q 922 = 1 → ¬ m.q 924 = 1 → ¬ m.q 933 = 1 → ¬ m.q 1014 = 1 → ¬ m.q 1743 = 1 → ¬ m.v 105 = m.v 285 → ¬ m.v 114 = m.v 204 → ¬ m.v 123 = m.v 195 → ¬ m.v 103 = m.v 285 → ¬ m.v 112 = m.v 204 → ¬ m.v 123 = m.v 193 → ¬ m.v 102 = m.v 285 → ¬ m.v 112 = m.v 195 → ¬ m.v 114 = m.v 193 → ¬ m.v 102 = m.v 204 → ¬ m.v 103 = m.v 195 → ¬ m.v 105 = m.v 193 → ¬ m.v 102 = m.v 123 → ¬ m.v 103 = m.v 114 → ¬ m.v 105 = m.v 112 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 2, 3, 4, 6]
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

theorem c21883 (m : Model) : ¬ m.q 922 = 1 → ¬ m.q 926 = 1 → ¬ m.q 935 = 1 → ¬ m.q 1016 = 1 → ¬ m.q 1745 = 1 → ¬ m.v 107 = m.v 287 → ¬ m.v 116 = m.v 206 → ¬ m.v 125 = m.v 197 → ¬ m.v 103 = m.v 287 → ¬ m.v 112 = m.v 206 → ¬ m.v 125 = m.v 193 → ¬ m.v 102 = m.v 287 → ¬ m.v 112 = m.v 197 → ¬ m.v 116 = m.v 193 → ¬ m.v 102 = m.v 206 → ¬ m.v 103 = m.v 197 → ¬ m.v 107 = m.v 193 → ¬ m.v 102 = m.v 125 → ¬ m.v 103 = m.v 116 → ¬ m.v 107 = m.v 112 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 2, 3, 4, 8]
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

theorem c21884 (m : Model) : ¬ m.q 923 = 1 → ¬ m.q 924 = 1 → ¬ m.q 942 = 1 → ¬ m.q 1023 = 1 → ¬ m.q 1752 = 1 → ¬ m.v 105 = m.v 294 → ¬ m.v 114 = m.v 213 → ¬ m.v 132 = m.v 195 → ¬ m.v 104 = m.v 294 → ¬ m.v 113 = m.v 213 → ¬ m.v 132 = m.v 194 → ¬ m.v 102 = m.v 294 → ¬ m.v 113 = m.v 195 → ¬ m.v 114 = m.v 194 → ¬ m.v 102 = m.v 213 → ¬ m.v 104 = m.v 195 → ¬ m.v 105 = m.v 194 → ¬ m.v 102 = m.v 132 → ¬ m.v 104 = m.v 114 → ¬ m.v 105 = m.v 113 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 2, 3, 5, 6]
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

theorem c21885 (m : Model) : ¬ m.q 923 = 1 → ¬ m.q 925 = 1 → ¬ m.q 943 = 1 → ¬ m.q 1024 = 1 → ¬ m.q 1753 = 1 → ¬ m.v 106 = m.v 295 → ¬ m.v 115 = m.v 214 → ¬ m.v 133 = m.v 196 → ¬ m.v 104 = m.v 295 → ¬ m.v 113 = m.v 214 → ¬ m.v 133 = m.v 194 → ¬ m.v 102 = m.v 295 → ¬ m.v 113 = m.v 196 → ¬ m.v 115 = m.v 194 → ¬ m.v 102 = m.v 214 → ¬ m.v 104 = m.v 196 → ¬ m.v 106 = m.v 194 → ¬ m.v 102 = m.v 133 → ¬ m.v 104 = m.v 115 → ¬ m.v 106 = m.v 113 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 2, 3, 5, 7]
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

theorem c21900 (m : Model) : ¬ m.q 1013 = 1 → ¬ m.q 1014 = 1 → ¬ m.q 1023 = 1 → ¬ m.q 1104 = 1 → ¬ m.q 2562 = 1 → ¬ m.v 114 = m.v 375 → ¬ m.v 123 = m.v 294 → ¬ m.v 132 = m.v 285 → ¬ m.v 113 = m.v 375 → ¬ m.v 122 = m.v 294 → ¬ m.v 132 = m.v 284 → ¬ m.v 112 = m.v 375 → ¬ m.v 122 = m.v 285 → ¬ m.v 123 = m.v 284 → ¬ m.v 112 = m.v 294 → ¬ m.v 113 = m.v 285 → ¬ m.v 114 = m.v 284 → ¬ m.v 112 = m.v 132 → ¬ m.v 113 = m.v 123 → ¬ m.v 114 = m.v 122 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 3, 4, 5, 6]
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

theorem c21901 (m : Model) : ¬ m.q 1013 = 1 → ¬ m.q 1015 = 1 → ¬ m.q 1024 = 1 → ¬ m.q 1105 = 1 → ¬ m.q 2563 = 1 → ¬ m.v 115 = m.v 376 → ¬ m.v 124 = m.v 295 → ¬ m.v 133 = m.v 286 → ¬ m.v 113 = m.v 376 → ¬ m.v 122 = m.v 295 → ¬ m.v 133 = m.v 284 → ¬ m.v 112 = m.v 376 → ¬ m.v 122 = m.v 286 → ¬ m.v 124 = m.v 284 → ¬ m.v 112 = m.v 295 → ¬ m.v 113 = m.v 286 → ¬ m.v 115 = m.v 284 → ¬ m.v 112 = m.v 133 → ¬ m.v 113 = m.v 124 → ¬ m.v 115 = m.v 122 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 3, 4, 5, 7]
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

theorem c21902 (m : Model) : ¬ m.q 1013 = 1 → ¬ m.q 1016 = 1 → ¬ m.q 1025 = 1 → ¬ m.q 1106 = 1 → ¬ m.q 2564 = 1 → ¬ m.v 116 = m.v 377 → ¬ m.v 125 = m.v 296 → ¬ m.v 134 = m.v 287 → ¬ m.v 113 = m.v 377 → ¬ m.v 122 = m.v 296 → ¬ m.v 134 = m.v 284 → ¬ m.v 112 = m.v 377 → ¬ m.v 122 = m.v 287 → ¬ m.v 125 = m.v 284 → ¬ m.v 112 = m.v 296 → ¬ m.v 113 = m.v 287 → ¬ m.v 116 = m.v 284 → ¬ m.v 112 = m.v 134 → ¬ m.v 113 = m.v 125 → ¬ m.v 116 = m.v 122 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 3, 4, 5, 8]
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

theorem c21904 (m : Model) : ¬ m.q 1014 = 1 → ¬ m.q 1016 = 1 → ¬ m.q 1034 = 1 → ¬ m.q 1115 = 1 → ¬ m.q 2573 = 1 → ¬ m.v 116 = m.v 386 → ¬ m.v 125 = m.v 305 → ¬ m.v 143 = m.v 287 → ¬ m.v 114 = m.v 386 → ¬ m.v 123 = m.v 305 → ¬ m.v 143 = m.v 285 → ¬ m.v 112 = m.v 386 → ¬ m.v 123 = m.v 287 → ¬ m.v 125 = m.v 285 → ¬ m.v 112 = m.v 305 → ¬ m.v 114 = m.v 287 → ¬ m.v 116 = m.v 285 → ¬ m.v 112 = m.v 143 → ¬ m.v 114 = m.v 125 → ¬ m.v 116 = m.v 123 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 3, 4, 6, 8]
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

theorem c21907 (m : Model) : ¬ m.q 1023 = 1 → ¬ m.q 1025 = 1 → ¬ m.q 1034 = 1 → ¬ m.q 1196 = 1 → ¬ m.q 2654 = 1 → ¬ m.v 116 = m.v 467 → ¬ m.v 134 = m.v 305 → ¬ m.v 143 = m.v 296 → ¬ m.v 114 = m.v 467 → ¬ m.v 132 = m.v 305 → ¬ m.v 143 = m.v 294 → ¬ m.v 113 = m.v 467 → ¬ m.v 132 = m.v 296 → ¬ m.v 134 = m.v 294 → ¬ m.v 113 = m.v 305 → ¬ m.v 114 = m.v 296 → ¬ m.v 116 = m.v 294 → ¬ m.v 113 = m.v 143 → ¬ m.v 114 = m.v 134 → ¬ m.v 116 = m.v 132 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 3, 5, 6, 8]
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

theorem c21908 (m : Model) : ¬ m.q 1024 = 1 → ¬ m.q 1025 = 1 → ¬ m.q 1043 = 1 → ¬ m.q 1205 = 1 → ¬ m.q 2663 = 1 → ¬ m.v 116 = m.v 476 → ¬ m.v 134 = m.v 314 → ¬ m.v 152 = m.v 296 → ¬ m.v 115 = m.v 476 → ¬ m.v 133 = m.v 314 → ¬ m.v 152 = m.v 295 → ¬ m.v 113 = m.v 476 → ¬ m.v 133 = m.v 296 → ¬ m.v 134 = m.v 295 → ¬ m.v 113 = m.v 314 → ¬ m.v 115 = m.v 296 → ¬ m.v 116 = m.v 295 → ¬ m.v 113 = m.v 152 → ¬ m.v 115 = m.v 134 → ¬ m.v 116 = m.v 133 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 3, 5, 7, 8]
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

theorem c21911 (m : Model) : ¬ m.q 1104 = 1 → ¬ m.q 1106 = 1 → ¬ m.q 1115 = 1 → ¬ m.q 1196 = 1 → ¬ m.q 3383 = 1 → ¬ m.v 125 = m.v 467 → ¬ m.v 134 = m.v 386 → ¬ m.v 143 = m.v 377 → ¬ m.v 123 = m.v 467 → ¬ m.v 132 = m.v 386 → ¬ m.v 143 = m.v 375 → ¬ m.v 122 = m.v 467 → ¬ m.v 132 = m.v 377 → ¬ m.v 134 = m.v 375 → ¬ m.v 122 = m.v 386 → ¬ m.v 123 = m.v 377 → ¬ m.v 125 = m.v 375 → ¬ m.v 122 = m.v 143 → ¬ m.v 123 = m.v 134 → ¬ m.v 125 = m.v 132 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 4, 5, 6, 8]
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

theorem c21912 (m : Model) : ¬ m.q 1105 = 1 → ¬ m.q 1106 = 1 → ¬ m.q 1124 = 1 → ¬ m.q 1205 = 1 → ¬ m.q 3392 = 1 → ¬ m.v 125 = m.v 476 → ¬ m.v 134 = m.v 395 → ¬ m.v 152 = m.v 377 → ¬ m.v 124 = m.v 476 → ¬ m.v 133 = m.v 395 → ¬ m.v 152 = m.v 376 → ¬ m.v 122 = m.v 476 → ¬ m.v 133 = m.v 377 → ¬ m.v 134 = m.v 376 → ¬ m.v 122 = m.v 395 → ¬ m.v 124 = m.v 377 → ¬ m.v 125 = m.v 376 → ¬ m.v 122 = m.v 152 → ¬ m.v 124 = m.v 134 → ¬ m.v 125 = m.v 133 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 4, 5, 7, 8]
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

theorem c21913 (m : Model) : ¬ m.q 1114 = 1 → ¬ m.q 1115 = 1 → ¬ m.q 1124 = 1 → ¬ m.q 1286 = 1 → ¬ m.q 3473 = 1 → ¬ m.v 125 = m.v 557 → ¬ m.v 143 = m.v 395 → ¬ m.v 152 = m.v 386 → ¬ m.v 124 = m.v 557 → ¬ m.v 142 = m.v 395 → ¬ m.v 152 = m.v 385 → ¬ m.v 123 = m.v 557 → ¬ m.v 142 = m.v 386 → ¬ m.v 143 = m.v 385 → ¬ m.v 123 = m.v 395 → ¬ m.v 124 = m.v 386 → ¬ m.v 125 = m.v 385 → ¬ m.v 123 = m.v 152 → ¬ m.v 124 = m.v 143 → ¬ m.v 125 = m.v 142 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 4, 6, 7, 8]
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

theorem c21914 (m : Model) : ¬ m.q 1195 = 1 → ¬ m.q 1196 = 1 → ¬ m.q 1205 = 1 → ¬ m.q 1286 = 1 → ¬ m.q 4202 = 1 → ¬ m.v 134 = m.v 557 → ¬ m.v 143 = m.v 476 → ¬ m.v 152 = m.v 467 → ¬ m.v 133 = m.v 557 → ¬ m.v 142 = m.v 476 → ¬ m.v 152 = m.v 466 → ¬ m.v 132 = m.v 557 → ¬ m.v 142 = m.v 467 → ¬ m.v 143 = m.v 466 → ¬ m.v 132 = m.v 476 → ¬ m.v 133 = m.v 467 → ¬ m.v 134 = m.v 466 → ¬ m.v 132 = m.v 152 → ¬ m.v 133 = m.v 143 → ¬ m.v 134 = m.v 142 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![1, 5, 6, 7, 8]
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

theorem c21916 (m : Model) : ¬ m.q 1742 = 1 → ¬ m.q 1744 = 1 → ¬ m.q 1753 = 1 → ¬ m.q 1834 = 1 → ¬ m.q 2563 = 1 → ¬ m.v 196 = m.v 376 → ¬ m.v 205 = m.v 295 → ¬ m.v 214 = m.v 286 → ¬ m.v 194 = m.v 376 → ¬ m.v 203 = m.v 295 → ¬ m.v 214 = m.v 284 → ¬ m.v 193 = m.v 376 → ¬ m.v 203 = m.v 286 → ¬ m.v 205 = m.v 284 → ¬ m.v 193 = m.v 295 → ¬ m.v 194 = m.v 286 → ¬ m.v 196 = m.v 284 → ¬ m.v 193 = m.v 214 → ¬ m.v 194 = m.v 205 → ¬ m.v 196 = m.v 203 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![2, 3, 4, 5, 7]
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

theorem c21917 (m : Model) : ¬ m.q 1742 = 1 → ¬ m.q 1745 = 1 → ¬ m.q 1754 = 1 → ¬ m.q 1835 = 1 → ¬ m.q 2564 = 1 → ¬ m.v 197 = m.v 377 → ¬ m.v 206 = m.v 296 → ¬ m.v 215 = m.v 287 → ¬ m.v 194 = m.v 377 → ¬ m.v 203 = m.v 296 → ¬ m.v 215 = m.v 284 → ¬ m.v 193 = m.v 377 → ¬ m.v 203 = m.v 287 → ¬ m.v 206 = m.v 284 → ¬ m.v 193 = m.v 296 → ¬ m.v 194 = m.v 287 → ¬ m.v 197 = m.v 284 → ¬ m.v 193 = m.v 215 → ¬ m.v 194 = m.v 206 → ¬ m.v 197 = m.v 203 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![2, 3, 4, 5, 8]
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

theorem c21919 (m : Model) : ¬ m.q 1743 = 1 → ¬ m.q 1745 = 1 → ¬ m.q 1763 = 1 → ¬ m.q 1844 = 1 → ¬ m.q 2573 = 1 → ¬ m.v 197 = m.v 386 → ¬ m.v 206 = m.v 305 → ¬ m.v 224 = m.v 287 → ¬ m.v 195 = m.v 386 → ¬ m.v 204 = m.v 305 → ¬ m.v 224 = m.v 285 → ¬ m.v 193 = m.v 386 → ¬ m.v 204 = m.v 287 → ¬ m.v 206 = m.v 285 → ¬ m.v 193 = m.v 305 → ¬ m.v 195 = m.v 287 → ¬ m.v 197 = m.v 285 → ¬ m.v 193 = m.v 224 → ¬ m.v 195 = m.v 206 → ¬ m.v 197 = m.v 204 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![2, 3, 4, 6, 8]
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

theorem c21922 (m : Model) : ¬ m.q 1752 = 1 → ¬ m.q 1754 = 1 → ¬ m.q 1763 = 1 → ¬ m.q 1925 = 1 → ¬ m.q 2654 = 1 → ¬ m.v 197 = m.v 467 → ¬ m.v 215 = m.v 305 → ¬ m.v 224 = m.v 296 → ¬ m.v 195 = m.v 467 → ¬ m.v 213 = m.v 305 → ¬ m.v 224 = m.v 294 → ¬ m.v 194 = m.v 467 → ¬ m.v 213 = m.v 296 → ¬ m.v 215 = m.v 294 → ¬ m.v 194 = m.v 305 → ¬ m.v 195 = m.v 296 → ¬ m.v 197 = m.v 294 → ¬ m.v 194 = m.v 224 → ¬ m.v 195 = m.v 215 → ¬ m.v 197 = m.v 213 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![2, 3, 5, 6, 8]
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

theorem c21925 (m : Model) : ¬ m.q 1833 = 1 → ¬ m.q 1834 = 1 → ¬ m.q 1843 = 1 → ¬ m.q 1924 = 1 → ¬ m.q 3382 = 1 → ¬ m.v 205 = m.v 466 → ¬ m.v 214 = m.v 385 → ¬ m.v 223 = m.v 376 → ¬ m.v 204 = m.v 466 → ¬ m.v 213 = m.v 385 → ¬ m.v 223 = m.v 375 → ¬ m.v 203 = m.v 466 → ¬ m.v 213 = m.v 376 → ¬ m.v 214 = m.v 375 → ¬ m.v 203 = m.v 385 → ¬ m.v 204 = m.v 376 → ¬ m.v 205 = m.v 375 → ¬ m.v 203 = m.v 223 → ¬ m.v 204 = m.v 214 → ¬ m.v 205 = m.v 213 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![2, 4, 5, 6, 7]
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

theorem c21926 (m : Model) : ¬ m.q 1833 = 1 → ¬ m.q 1835 = 1 → ¬ m.q 1844 = 1 → ¬ m.q 1925 = 1 → ¬ m.q 3383 = 1 → ¬ m.v 206 = m.v 467 → ¬ m.v 215 = m.v 386 → ¬ m.v 224 = m.v 377 → ¬ m.v 204 = m.v 467 → ¬ m.v 213 = m.v 386 → ¬ m.v 224 = m.v 375 → ¬ m.v 203 = m.v 467 → ¬ m.v 213 = m.v 377 → ¬ m.v 215 = m.v 375 → ¬ m.v 203 = m.v 386 → ¬ m.v 204 = m.v 377 → ¬ m.v 206 = m.v 375 → ¬ m.v 203 = m.v 224 → ¬ m.v 204 = m.v 215 → ¬ m.v 206 = m.v 213 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![2, 4, 5, 6, 8]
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

theorem c21931 (m : Model) : ¬ m.q 2562 = 1 → ¬ m.q 2564 = 1 → ¬ m.q 2573 = 1 → ¬ m.q 2654 = 1 → ¬ m.q 3383 = 1 → ¬ m.v 287 = m.v 467 → ¬ m.v 296 = m.v 386 → ¬ m.v 305 = m.v 377 → ¬ m.v 285 = m.v 467 → ¬ m.v 294 = m.v 386 → ¬ m.v 305 = m.v 375 → ¬ m.v 284 = m.v 467 → ¬ m.v 294 = m.v 377 → ¬ m.v 296 = m.v 375 → ¬ m.v 284 = m.v 386 → ¬ m.v 285 = m.v 377 → ¬ m.v 287 = m.v 375 → ¬ m.v 284 = m.v 305 → ¬ m.v 285 = m.v 296 → ¬ m.v 287 = m.v 294 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![3, 4, 5, 6, 8]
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

theorem c21932 (m : Model) : ¬ m.q 2563 = 1 → ¬ m.q 2564 = 1 → ¬ m.q 2582 = 1 → ¬ m.q 2663 = 1 → ¬ m.q 3392 = 1 → ¬ m.v 287 = m.v 476 → ¬ m.v 296 = m.v 395 → ¬ m.v 314 = m.v 377 → ¬ m.v 286 = m.v 476 → ¬ m.v 295 = m.v 395 → ¬ m.v 314 = m.v 376 → ¬ m.v 284 = m.v 476 → ¬ m.v 295 = m.v 377 → ¬ m.v 296 = m.v 376 → ¬ m.v 284 = m.v 395 → ¬ m.v 286 = m.v 377 → ¬ m.v 287 = m.v 376 → ¬ m.v 284 = m.v 314 → ¬ m.v 286 = m.v 296 → ¬ m.v 287 = m.v 295 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![3, 4, 5, 7, 8]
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

theorem c21933 (m : Model) : ¬ m.q 2572 = 1 → ¬ m.q 2573 = 1 → ¬ m.q 2582 = 1 → ¬ m.q 2744 = 1 → ¬ m.q 3473 = 1 → ¬ m.v 287 = m.v 557 → ¬ m.v 305 = m.v 395 → ¬ m.v 314 = m.v 386 → ¬ m.v 286 = m.v 557 → ¬ m.v 304 = m.v 395 → ¬ m.v 314 = m.v 385 → ¬ m.v 285 = m.v 557 → ¬ m.v 304 = m.v 386 → ¬ m.v 305 = m.v 385 → ¬ m.v 285 = m.v 395 → ¬ m.v 286 = m.v 386 → ¬ m.v 287 = m.v 385 → ¬ m.v 285 = m.v 314 → ¬ m.v 286 = m.v 305 → ¬ m.v 287 = m.v 304 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![3, 4, 6, 7, 8]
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

theorem c21934 (m : Model) : ¬ m.q 2653 = 1 → ¬ m.q 2654 = 1 → ¬ m.q 2663 = 1 → ¬ m.q 2744 = 1 → ¬ m.q 4202 = 1 → ¬ m.v 296 = m.v 557 → ¬ m.v 305 = m.v 476 → ¬ m.v 314 = m.v 467 → ¬ m.v 295 = m.v 557 → ¬ m.v 304 = m.v 476 → ¬ m.v 314 = m.v 466 → ¬ m.v 294 = m.v 557 → ¬ m.v 304 = m.v 467 → ¬ m.v 305 = m.v 466 → ¬ m.v 294 = m.v 476 → ¬ m.v 295 = m.v 467 → ¬ m.v 296 = m.v 466 → ¬ m.v 294 = m.v 314 → ¬ m.v 295 = m.v 305 → ¬ m.v 296 = m.v 304 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![3, 5, 6, 7, 8]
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

theorem c21935 (m : Model) : ¬ m.q 3382 = 1 → ¬ m.q 3383 = 1 → ¬ m.q 3392 = 1 → ¬ m.q 3473 = 1 → ¬ m.q 4202 = 1 → ¬ m.v 377 = m.v 557 → ¬ m.v 386 = m.v 476 → ¬ m.v 395 = m.v 467 → ¬ m.v 376 = m.v 557 → ¬ m.v 385 = m.v 476 → ¬ m.v 395 = m.v 466 → ¬ m.v 375 = m.v 557 → ¬ m.v 385 = m.v 467 → ¬ m.v 386 = m.v 466 → ¬ m.v 375 = m.v 476 → ¬ m.v 376 = m.v 467 → ¬ m.v 377 = m.v 466 → ¬ m.v 375 = m.v 395 → ¬ m.v 376 = m.v 386 → ¬ m.v 377 = m.v 385 → False := by
  intro z0 z1 z2 z3 z4 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  let v : Fin 5 → Fin 9 := ![4, 5, 6, 7, 8]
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


end RectangularCircumradii.Signed.Nine
