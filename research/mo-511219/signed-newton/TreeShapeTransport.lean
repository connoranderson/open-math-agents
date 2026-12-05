import ShapeRelabel
import TreeVertexPaths
import DualLinked

open Classical Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem family_edges {S : Finset G.edgeSet} {e : Finset V} (he : e∈family G S) : e.card=2 := by
  obtain ⟨a,_,rfl⟩:=mem_map.mp he
  exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet a.prop)

omit [Fintype V] [DecidableRel G.Adj] in
theorem family_overlap (a b : G.edgeSet) :
    ShapeLookup.overlap (rawEdge G a) (rawEdge G b) ↔ G.lineGraph.Adj a b := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  unfold ShapeLookup.overlap
  rw [(rawEdge G).injective.ne_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,Sym2.mem_toFinset.mp (mem_inter.mp h).1,Sym2.mem_toFinset.mp (mem_inter.mp h).2⟩
  · rintro ⟨v,va,vb⟩
    exact ⟨v,mem_inter.mpr ⟨Sym2.mem_toFinset.mpr va,Sym2.mem_toFinset.mpr vb⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem family_count (S : Finset G.edgeSet) :
    ShapeLookup.meetCount (family G S)=(AssocDual.meetingPairs G S).card := by
  classical
  rw [ShapeLookup.count_rel]
  change ShapeLookup.relCount ShapeLookup.overlap (S.map (rawEdge G))=_
  rw [ShapeLookup.relCount_map _ (G.lineGraph.Adj) _ (family_overlap G) S]
  unfold ShapeLookup.relCount AssocDual.meetingPairs
  apply congrArg Finset.card
  apply filter_congr
  intro P _
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem family_linked (S : Finset G.edgeSet) :
    ShapeLookup.linked (family G S) ↔ AssocDual.edgeLinked G S := by
  classical
  rw [ShapeLookup.linked_rel]
  change ShapeLookup.relLinked ShapeLookup.overlap (S.map (rawEdge G)) ↔ _
  rw [ShapeLookup.relLinked_map _ G.lineGraph.Adj _ (family_overlap G) S]
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro L R cover dis lp rp
    have eq : S\L=R := by rw [←cover,union_sdiff_cancel_left dis]
    obtain ⟨x,hx,y,hy,c⟩:=h L (mem_powerset.mpr (cover ▸ subset_union_left)) lp (eq ▸ rp)
    exact ⟨x,hx,y,eq ▸ hy,c⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro L sub lp rp
    exact h L (S\L) (union_sdiff_of_subset (mem_powerset.mp sub)) (disjoint_left.mpr (fun _ hL hN=>(mem_sdiff.mp hN).2 hL)) lp rp

end AssocThird.Tree
#print axioms AssocThird.Tree.family_count
#print axioms AssocThird.Tree.family_linked
