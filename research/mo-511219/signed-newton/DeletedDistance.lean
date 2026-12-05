import FanSize
open Classical Finset OMA.S_mo_511219
namespace AssocMarked

theorem deleted_of_adj {n : ℕ} (hn : 2≤n) {U V : Tri n} (adj : (assoc n).Adj U V) :
    (U.val \ V.val).card=1 := by
  have hc : U.val.card=V.val.card := (AssocEnum.size_tri hn U).trans (AssocEnum.size_tri hn V).symm
  have symm:=card_sdiff_comm hc
  obtain ⟨_,h|h⟩:=(SimpleGraph.fromRel_adj _ _ _).mp adj <;> change _=1 at h <;> omega

private theorem deleted_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨xa,xc⟩:=mem_sdiff.mp hx
    by_cases xb : x∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨xb,xc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xa,xb⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem deleted_le_walk {n : ℕ} (hn : 2≤n) {U V : Tri n} (p : (assoc n).Walk U V) :
    (U.val \ V.val).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons U W V adj rest ih =>
    have bound:=deleted_triangle U.val W.val V.val
    rw [deleted_of_adj hn adj] at bound
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem deleted_le_dist {n : ℕ} (hn : 2≤n) {U V : Tri n} (reach : (assoc n).Reachable U V) :
    (U.val \ V.val).card ≤ (assoc n).dist U V := by
  obtain ⟨p,hp⟩:=reach.exists_walk_length_eq_dist
  exact hp ▸ deleted_le_walk hn p

#print axioms deleted_le_dist
end AssocMarked
