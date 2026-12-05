import ShapeCompression
import TreeConcretePaths
import TreeShapeTransport

open Classical Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem three_path_count (tree : G.IsTree) :
    totalLayer G 3=2*(((univ : Finset G.edgeSet).powersetCard 3).filter (fun S=>(AssocDual.meetingPairs G S).card=2)).card := by
  apply ordered_supports G tree 3 (by decide)
  intro S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨sz,h⟩
    apply (realizes_three_iff G S).mpr
    exact (ShapeLookup.three_any _ (fun _=>family_edges G) (by simpa only [family,card_map] using sz)).mp ((family_count G S).trans h)
  · intro pat
    obtain ⟨_,_,w,hp,len,eq⟩:=pat
    have sz : S.card=3 := eq ▸ (support_card G hp).trans len
    refine ⟨sz,?_⟩
    rw [←family_count]
    exact (ShapeLookup.three_any _ (fun _=>family_edges G) (by simpa only [family,card_map] using sz)).mpr
      ((realizes_three_iff G S).mp ⟨_,_,w,hp,len,eq⟩)

theorem four_path_count (tree : G.IsTree) :
    totalLayer G 4=2*(((univ : Finset G.edgeSet).powersetCard 4).filter (fun S=>
      AssocDual.edgeLinked G S ∧ (AssocDual.meetingPairs G S).card=3)).card := by
  apply ordered_supports G tree 4 (by decide)
  intro S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨sz,linked,h⟩
    apply (realizes_four_iff G S).mpr
    exact (ShapeLookup.four_any _ (fun _=>family_edges G) (by simpa only [family,card_map] using sz)).mp
      ⟨(family_linked G S).mpr linked,(family_count G S).trans h⟩
  · intro pat
    obtain ⟨_,_,w,hp,len,eq⟩:=pat
    have sz : S.card=4 := eq ▸ (support_card G hp).trans len
    refine ⟨sz,?_⟩
    rw [←family_count,←family_linked]
    exact (ShapeLookup.four_any _ (fun _=>family_edges G) (by simpa only [family,card_map] using sz)).mpr
      ((realizes_four_iff G S).mp ⟨_,_,w,hp,len,eq⟩)

end AssocThird.Tree
#print axioms AssocThird.Tree.three_path_count
#print axioms AssocThird.Tree.four_path_count
