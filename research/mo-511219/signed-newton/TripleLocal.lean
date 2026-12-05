import RankThreeIncidence

open Classical Finset
namespace AssocMarked.RankThree
variable {α : Type*} [DecidableEq α]

/-- In a graph of maximum degree four, at most six connected triples contain an edge. -/
theorem connected_edge_local {X : Finset α} {E : Finset (Finset α)} (he : E⊆X.powersetCard 2)
    (deg : ∀ x∈X,(X.filter (fun y => x≠y ∧ {x,y}∈E)).card ≤4)
    (e : Finset α) (ee : e∈E) : ((connected X E).filter (e⊆·)).card ≤6 := by
  classical
  obtain ⟨es,sz⟩:=mem_powersetCard.mp (he ee)
  obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp sz
  have ax := es (mem_insert_self a {b})
  have bx := es (mem_insert_of_mem (mem_singleton_self b))
  let N (t : α) := X.filter fun y => t≠y ∧ {t,y}∈E
  have ba : b∈N a := mem_filter.mpr ⟨bx,ab,ee⟩
  have aa : a∈N b := mem_filter.mpr ⟨ax,ab.symm,(Finset.pair_comm a b) ▸ ee⟩
  let extensions := (N a).erase b ∪ (N b).erase a
  have small : extensions.card ≤ 6 := by
    have bound:=card_union_le ((N a).erase b) ((N b).erase a)
    rw [card_erase_of_mem ba,card_erase_of_mem aa] at bound
    have da : (N a).card≤4:=deg a ax
    have db : (N b).card≤4:=deg b bx
    dsimp only [extensions]
    omega
  have cover : (connected X E).filter ({a,b}⊆·) ⊆ extensions.image (fun z=>insert z {a,b}) := by
    intro T ht
    obtain ⟨ct,esub⟩:=mem_filter.mp ht
    obtain ⟨tq,enough⟩:=mem_filter.mp ct
    obtain ⟨ts,tcard⟩:=mem_powersetCard.mp tq
    obtain ⟨z,zt,zab⟩:=exists_mem_notMem_of_card_lt_card (show ({a,b}:Finset α).card<T.card by omega)
    have za : z≠a := fun h=>zab (h ▸ mem_insert_self ..)
    have zb : z≠b := fun h=>zab (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have eqT : insert z {a,b}=T := eq_of_subset_of_card_le (insert_subset zt esub) (by rw [card_insert_of_notMem zab,sz,tcard])
    have other : ∃ f ∈ E.filter (·⊆T), f∉({{a,b}} : Finset (Finset α)) := by
      apply exists_mem_notMem_of_card_lt_card
      rw [card_singleton]
      change 2≤(E.filter (·⊆T)).card at enough
      omega
    obtain ⟨f,hf,ne⟩:=other
    obtain ⟨fe,fs⟩:=mem_filter.mp hf
    obtain ⟨p,q,pq,eq⟩:=card_eq_two.mp (mem_powersetCard.mp (he fe)).2
    subst f
    have pp:=fs (mem_insert_self p {q})
    have qq:=fs (mem_insert_of_mem (mem_singleton_self q))
    rw [←eqT] at pp qq
    simp only [mem_insert,mem_singleton] at pp qq ne
    have member : {a,z}∈E ∨ {b,z}∈E := by
      rcases pp with hp|hp|hp <;> rcases qq with hq|hq|hq <;> subst p <;> subst q
      · exact False.elim (pq rfl)
      · exact Or.inl (by simpa only [Finset.pair_comm z a] using fe)
      · exact Or.inr (by simpa only [Finset.pair_comm z b] using fe)
      · exact Or.inl fe
      · exact False.elim (pq rfl)
      · exact False.elim (ne rfl)
      · exact Or.inr fe
      · exact False.elim (ne (Finset.pair_comm b a))
      · exact False.elim (pq rfl)
    apply mem_image.mpr
    refine ⟨z,?_,eqT⟩
    rcases member with az|bz
    · exact mem_union_left _ (mem_erase.mpr ⟨zb,mem_filter.mpr ⟨ts zt,za.symm,az⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨za,mem_filter.mpr ⟨ts zt,zb.symm,bz⟩⟩)
  exact (card_le_card cover).trans (card_image_le.trans small)

end AssocMarked.RankThree
#print axioms AssocMarked.RankThree.connected_edge_local
