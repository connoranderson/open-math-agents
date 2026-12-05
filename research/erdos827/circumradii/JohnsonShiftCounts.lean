import JohnsonCliqueShift

/-! The two monotone statistics for a single compression. -/
open Finset
namespace JohnsonNine

theorem triples_shift (i : Fin 8) {F : Finset Vertex}
    (tri : F ⊆ (univ : Vertex).powersetCard 3) : shifted i F ⊆ (univ : Vertex).powersetCard 3 := by
  intro T ht
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
  have h := (mem_powersetCard.mp (tri hu)).2
  apply mem_powersetCard.mpr
  refine ⟨subset_univ _,?_⟩
  unfold Slide.dest
  split <;> simpa using h

private theorem common_two {Q T U : Vertex} (hq : Q.card=4)
    (ht : T∈Q.powersetCard 3) (hu : U∈Q.powersetCard 3) (ne : T≠U) : (T∩U).card=2 := by
  obtain ⟨tq,tc⟩ := mem_powersetCard.mp ht
  obtain ⟨uq,uc⟩ := mem_powersetCard.mp hu
  have union := card_le_card (union_subset tq uq)
  have both := card_union_add_card_inter T U
  have lt : (T∩U).card<3 := by
    by_contra! g
    have et : T∩U=T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have eu : T∩U=U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (et.symm.trans eu)
  omega

theorem tetra_shift (i : Fin 8) (F : Finset Vertex) : tetrahedra F ≤ tetrahedra (shifted i F) := by
  apply configuration_count i F ((univ : Vertex).powersetCard 4) (swapV i) (swapV_swapV i)
    (p:=fun Q => Q.powersetCard 3)
  · intro Q hQ
    simpa only [mem_powersetCard,subset_univ,true_and,card_swapV] using hQ
  · intro Q _ T
    simp only [mem_powersetCard,card_swapV,and_congr_left_iff]
    intro _
    constructor <;> intro h
    · simpa using swapV_mono i h
    · simpa using swapV_mono i h
  · exact fun _ _ _ ht => (mem_powersetCard.mp ht).2
  · exact fun _ hq _ ht _ hu ne => common_two (mem_powersetCard.mp hq).2 ht hu ne

private def edges : Finset (Vertex × Vertex) :=
  let V := (univ : Vertex).powersetCard 3
  (V ×ˢ V).filter (fun p => (p.1∩p.2).card=2)

private theorem mem_edges (T U : Vertex) :
    (T,U) ∈ edges ↔ (T.card=3 ∧ U.card=3) ∧ (T∩U).card=2 := by
  simp only [edges,mem_filter,mem_product,mem_powersetCard,subset_univ,true_and]

private def ends (e : Vertex × Vertex) : Finset Vertex := {e.1,e.2}

private theorem count_internal {F : Finset Vertex} (tri : F ⊆ (univ : Vertex).powersetCard 3) :
    internal F = (edges.filter (fun e => ends e ⊆ F)).card := by
  have h : edges.filter (fun e => ends e ⊆ F) =
      (F ×ˢ F).filter (fun p => (p.1 ∩ p.2).card=2) := by
    ext ⟨T,U⟩
    simp only [edges,ends,mem_filter,mem_product,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun x => ⟨x.2,x.1.2⟩, fun x => ⟨⟨⟨tri x.1.1,tri x.1.2⟩,x.2⟩,x.1⟩⟩
  rw [h, card_eq_sum_ones, sum_filter, sum_product]
  unfold internal
  apply sum_congr rfl
  intro T _
  rw [card_eq_sum_ones, sum_filter]

private theorem swap_inter (i : Fin 8) (T U : Vertex) :
    (swapV i T ∩ swapV i U).card = (T ∩ U).card := by
  simp only [swapV, ← map_inter, card_map]

private theorem edges_shift (i : Fin 8) (F : Finset Vertex) (D : Finset (Vertex × Vertex))
    (hD : ∀ T U : Vertex, (T,U)∈D ↔ (T.card=3 ∧ U.card=3) ∧ (T∩U).card=2) :
    (D.filter (fun p => ends p ⊆ F)).card ≤ (D.filter (fun p => ends p ⊆ shifted i F)).card := by
  let s := fun p : Vertex × Vertex => (swapV i p.1,swapV i p.2)
  apply configuration_count i F D s (fun x => by simp [s]) (p:=ends)
  · rintro ⟨T,U⟩ h
    change (swapV i T,swapV i U)∈D
    rw [hD,card_swapV,card_swapV,swap_inter]
    exact (hD T U).mp h
  · rintro ⟨T,U⟩ _ V
    simp only [ends,s,mem_insert,mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h|h)
      · exact Or.inl (by simpa using congrArg (swapV i) h)
      · exact Or.inr (by simpa using congrArg (swapV i) h)
  · rintro ⟨T,U⟩ he V hv
    obtain ⟨⟨ht,hu⟩,_⟩ := (hD T U).mp he
    rcases (show V=T ∨ V=U by simpa only [ends,mem_insert,mem_singleton] using hv) with rfl|rfl
    · exact ht
    · exact hu
  · rintro ⟨T,U⟩ he V hv W hw ne
    obtain ⟨_,h⟩ := (hD T U).mp he
    simp only [ends,mem_insert,mem_singleton] at hv hw
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> subst V <;> subst W <;>
      first | exact h | exact inter_comm T U ▸ h | exact (ne rfl).elim

theorem internal_shift (i : Fin 8) {F : Finset Vertex} (tri : F ⊆ (univ : Vertex).powersetCard 3) :
    internal F ≤ internal (shifted i F) := by
  rw [count_internal tri,count_internal (triples_shift i tri)]
  exact edges_shift i F edges mem_edges

end JohnsonNine
