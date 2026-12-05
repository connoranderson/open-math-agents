import JohnsonShiftCounts

/-! A family of triples can be shifted without losing an internal Johnson edge or a tetrahedron. -/
open Finset
namespace JohnsonNine

theorem exists_downward {F : Finset (Finset (Fin 9))}
    (hF : F ⊆ (univ : Finset (Fin 9)).powersetCard 3) :
    ∃ F' ⊆ (univ : Finset (Fin 9)).powersetCard 3, downward F' ∧ F'.card=F.card ∧
      internal F ≤ internal F' ∧ tetrahedra F ≤ tetrahedra F' := by
  classical
  suffices aux : ∀ n, ∀ A : Finset Vertex, (∑ T ∈ A, mass T) = n →
      A ⊆ (univ : Vertex).powersetCard 3 →
      ∃ B ⊆ (univ : Vertex).powersetCard 3, downward B ∧ B.card=A.card ∧
        internal A ≤ internal B ∧ tetrahedra A ≤ tetrahedra B by
    exact aux _ F rfl hF
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A wt tri
    by_cases down : downward A
    · exact ⟨A,tri,down,rfl,le_rfl,le_rfl⟩
    unfold downward at down
    push_neg at down
    obtain ⟨T,ht,i,high,low,missing⟩ := down
    have absent : swapV i T ∉ A := by rwa [shift_eq i high low]
    have light := Slide.weight_drop (swapV i) mass A (swapV_swapV i) ht (mass_lower i high low) absent
    rw [wt] at light
    obtain ⟨B,sub,db,cb,ib,qb⟩ := ih _ light (shifted i A) rfl (triples_shift i tri)
    exact ⟨B,sub,db,cb.trans (Slide.card_sorted _ _ _ (swapV_swapV i)),
      (internal_shift i tri).trans ib,(tetra_shift i A).trans qb⟩

end JohnsonNine
