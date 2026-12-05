import FanEnumeration
open Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked.SmallFaceTable
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

private instance (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance
private instance diagDec (n : ℕ) (d : Fin n × Fin n) : Decidable (IsDiag n d) := by
  unfold IsDiag;infer_instance
private instance crossDec {n : ℕ} (d e : Fin n × Fin n) : Decidable (Crosses d e) := by
  unfold Crosses;infer_instance

private def test {n : ℕ} (L T : Finset (Fin n × Fin n)) :=
  T ⊆ L ∧ (∀d∈T,∀e∈T,¬ Crosses d e) ∧ ∀d∈L,d∉T → ∃e∈T,Crosses d e

private instance testDec {n : ℕ} (L T : Finset (Fin n × Fin n)) : Decidable (test L T) := by
  unfold test;infer_instance

private theorem test_valid {n : ℕ} (L T : Finset (Fin n × Fin n))
    (legal : ∀d, d∈L ↔ IsDiag n d) (h : test L T) : IsTriangulation n T :=
  ⟨fun d hd=>(legal d).mp (h.1 hd),h.2.1,fun d hd=>h.2.2 d ((legal d).mpr hd)⟩

private theorem table_complete {n : ℕ} (table : Finset (Finset (Fin n × Fin n)))
    (valid : ∀T∈table,IsTriangulation n T) (hc : table.card=Nat.card (Tri n)) (U : Tri n) : U.val∈table := by
  classical
  let f (T : Tri n) := T.val
  have sub : (table : Set _) ⊆ Set.range f := fun T ht=>⟨⟨T,valid T ht⟩,rfl⟩
  have card : (Set.range f).ncard=Nat.card (Tri n) := Set.ncard_range_of_injective Subtype.val_injective
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_coe_finset,card,hc])
  change U.val∈(table : Set _)
  rw [eq]
  exact Set.mem_range_self U

private theorem count_table {n : ℕ} (table : Finset (Finset (Fin n × Fin n)))
    (valid : ∀T∈table,IsTriangulation n T) (hc : table.card=Nat.card (Tri n)) (U : Tri n) :
    Set.ncard {V : Tri n | Disjoint U.val V.val}=(table.filter (Disjoint U.val)).card := by
  classical
  rw [←Set.ncard_coe_finset]
  apply Set.ncard_congr (fun V _=>V.val)
  · intro V h;exact mem_filter.mpr ⟨table_complete table valid hc V,h⟩
  · intro _ _ _ _ eq;exact Subtype.ext eq
  · intro T h
    obtain ⟨t,hT⟩:=mem_filter.mp h
    exact ⟨⟨T,valid T t⟩,hT,rfl⟩

private def diagonals4 : Finset (Fin 4 × Fin 4) := {(0,2),(1,3)}
private def table4 : Finset (Finset (Fin 4 × Fin 4)) := {{(0,2)},
  {(1,3)}}
private theorem legal4 : ∀d, d∈diagonals4 ↔ IsDiag 4 d := by decide
private theorem test4 : ∀T∈table4,test diagonals4 T := by
  intro T h
  simp only [table4,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> decide
private theorem valid4 (T) (h : T∈table4) : IsTriangulation 4 T := test_valid _ _ legal4 (test4 T h)
private theorem card4 : table4.card=Nat.card (Tri 4) := by
  rw [show Nat.card (Tri 4)=catalan 2 from AssocEnum.triangulation_count 2,catalan_eq_centralBinom_div]
  decide
private theorem counts4 : ∀T∈table4,(table4.filter (Disjoint T)).card=1 := by
  intro T h
  simp only [table4,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> decide
theorem quadrilateral (U : Tri 4) : Set.ncard {V : Tri 4 | Disjoint U.val V.val}=1 := by
  rw [count_table table4 valid4 card4]
  exact counts4 _ (table_complete table4 valid4 card4 U)

private def diagonals5 : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,3),(1,4),(2,4)}
private def table5 : Finset (Finset (Fin 5 × Fin 5)) := {{(0,2),(0,3)},
  {(0,2),(2,4)},
  {(0,3),(1,3)},
  {(1,3),(1,4)},
  {(1,4),(2,4)}}
private theorem legal5 : ∀d, d∈diagonals5 ↔ IsDiag 5 d := by decide
private theorem test5 : ∀T∈table5,test diagonals5 T := by
  intro T h
  simp only [table5,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
private theorem valid5 (T) (h : T∈table5) : IsTriangulation 5 T := test_valid _ _ legal5 (test5 T h)
private theorem card5 : table5.card=Nat.card (Tri 5) := by
  rw [show Nat.card (Tri 5)=catalan 3 from AssocEnum.triangulation_count 3,catalan_eq_centralBinom_div]
  decide
private theorem counts5 : ∀T∈table5,(table5.filter (Disjoint T)).card=2 := by
  intro T h
  simp only [table5,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
theorem pentagon (U : Tri 5) : Set.ncard {V : Tri 5 | Disjoint U.val V.val}=2 := by
  rw [count_table table5 valid5 card5]
  exact counts5 _ (table_complete table5 valid5 card5 U)

private def diagonals6 : Finset (Fin 6 × Fin 6) := {(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)}
private def table6 : Finset (Finset (Fin 6 × Fin 6)) := {{(0,2),(0,3),(0,4)},
  {(0,2),(0,3),(3,5)},
  {(0,2),(0,4),(2,4)},
  {(0,2),(2,4),(2,5)},
  {(0,2),(2,5),(3,5)},
  {(0,3),(0,4),(1,3)},
  {(0,3),(1,3),(3,5)},
  {(0,4),(1,3),(1,4)},
  {(0,4),(1,4),(2,4)},
  {(1,3),(1,4),(1,5)},
  {(1,3),(1,5),(3,5)},
  {(1,4),(1,5),(2,4)},
  {(1,5),(2,4),(2,5)},
  {(1,5),(2,5),(3,5)}}
private theorem legal6 : ∀d, d∈diagonals6 ↔ IsDiag 6 d := by decide
private theorem test6 : ∀T∈table6,test diagonals6 T := by
  intro T h
  simp only [table6,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem valid6 (T) (h : T∈table6) : IsTriangulation 6 T := test_valid _ _ legal6 (test6 T h)
private theorem card6 : table6.card=Nat.card (Tri 6) := by
  rw [show Nat.card (Tri 6)=catalan 4 from AssocEnum.triangulation_count 4,catalan_eq_centralBinom_div]
  decide
private theorem counts6 : ∀T∈table6,4≤(table6.filter (Disjoint T)).card ∧ (table6.filter (Disjoint T)).card≤5 := by
  intro T h
  simp only [table6,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem hexagon (U : Tri 6) : 4≤Set.ncard {V : Tri 6 | Disjoint U.val V.val} ∧ Set.ncard {V : Tri 6 | Disjoint U.val V.val}≤5 := by
  rw [count_table table6 valid6 card6]
  exact counts6 _ (table_complete table6 valid6 card6 U)

#print axioms quadrilateral
#print axioms pentagon
#print axioms hexagon
end AssocMarked.SmallFaceTable
