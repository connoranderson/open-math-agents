import FiniteDualCoverage
import FiniteDualStats
import FourthFivePaths

open Finset SimpleGraph AssocThird.Tree
namespace AssocTreeCode
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : Code}

private def address (e : G ≃g c.graph) : V ↪ Code.Address :=
  e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem address_univ (e : G ≃g c.graph) : univ.map (address e)=c.vertices := by
  ext p
  constructor
  · intro m; obtain ⟨v,_,rfl⟩:=mem_map.mp m; exact (e v).prop
  · intro h
    let a : c.Vertex := ⟨p,h⟩
    exact mem_map.mpr ⟨e.symm a,mem_univ _,congrArg Subtype.val (e.apply_symm_apply a)⟩

omit [DecidableEq V] in
private theorem valence_address (e : G ≃g c.graph) (v : V) : c.valence (address e v) = G.degree v := by
  classical
  rw [Code.valence,←address_univ e,filter_map,card_map,←G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext w
  simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
  exact e.map_rel_iff

omit [DecidableEq V] in
theorem branches_iso (e : G ≃g c.graph) : c.branches=branchCount G := by
  classical
  rw [Code.branches,←address_univ e,filter_map,card_map]
  apply congrArg Finset.card
  apply filter_congr
  intro v _
  dsimp only [Function.comp_apply]
  rw [valence_address]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem gap_address (conn : G.Connected) (e : G ≃g c.graph) (u v : V) :
    Code.gap (address e u) (address e v) = G.dist u v := by
  rw [show Code.gap (address e u) (address e v) = c.graph.dist (e u) (e v) from c.gap_dist ..]
  obtain ⟨p,pl⟩:=conn.exists_walk_length_eq_dist u v
  let w := p.map e.toHom
  have wlen : w.length=p.length:=Walk.length_map ..
  have forward := c.graph.dist_le w
  obtain ⟨q,ql⟩ := w.reachable.exists_walk_length_eq_dist
  let back := q.map e.symm.toHom
  have backlen : back.length=q.length:=Walk.length_map ..
  have reverse := G.dist_le back
  change G.dist (e.symm (e u)) (e.symm (e v)) ≤ _ at reverse
  rw [e.symm_apply_apply,e.symm_apply_apply] at reverse
  exact (forward.trans_eq (wlen.trans pl)).antisymm (reverse.trans_eq (backlen.trans ql))

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem layerPairs_iso (conn : G.Connected) (e : G ≃g c.graph) (k : ℕ) : c.layerPairs k=totalLayer G k := by
  classical
  rw [Code.layerPairs,←address_univ e,←prodMap_map_product,filter_map,card_map,←orderedLayer_card]
  apply congrArg Finset.card
  ext ⟨u,v⟩
  simp only [mem_filter,mem_product,mem_univ,true_and,orderedLayer]
  change (Code.gap (address e u) (address e v)=k) ↔ G.dist u v=k
  rw [gap_address conn e]

theorem five_le_pairs {n : ℕ} (hn : 3≤n) (T : OMA.S_mo_511219.Tri n) :
    2*PolygonShell.Fifth.connectedClass T 5 4 ≤ totalLayer (AssocDual.graph T) 5 := by
  classical
  let G := AssocDual.graph T
  let F : Finset (Finset G.edgeSet) := univ.filter (fun S => realizes G S 5)
  have spec (S) : S∈F ↔ realizes G S 5 := by simp [F]
  have sub : AssocDual.treeClass G 5 4 ⊆ F := by
    intro S hs
    obtain ⟨mem,linked,ct⟩:=mem_filter.mp hs
    have sz := (mem_powersetCard.mp mem).2
    have center := AssocDual.contacts_centers hn T S linked
    change (AssocDual.meetingPairs G S).card=4 at ct
    rw [ct,sz] at center
    change 4=5-1+(AssocDual.centers G S).card at center
    have low := AssocDual.local_degree_two G (AssocDual.subcubic T) (show (AssocDual.centers G S).card=0 by omega)
    obtain ⟨u,v,w,hp,eq⟩ := AssocDual.pathSupport_of_linked G (AssocDual.isTree hn T) linked low
    exact (spec _).mpr ⟨u,v,w,hp,(support_card G hp).symm.trans (eq ▸ sz),eq⟩
  rw [AssocDual.class_eq]
  exact (Nat.mul_le_mul_left 2 (card_le_card sub)).trans_eq (ordered_supports G (AssocDual.isTree hn T) 5 (by decide) F spec).symm

theorem parameters_cover {n : ℕ} (hn : 3≤n) (T : OMA.S_mo_511219.Tri n) :
    ∃c∈codes (n-2), c.parameters.d=T.val.card ∧ c.parameters.b=PolygonShell.tripleClass T 3 ∧
      c.parameters.W=PolygonShell.tripleClass T 2 ∧ c.parameters.F=PolygonShell.fourPaths T ∧
      PolygonShell.Fifth.connectedClass T 5 4 ≤ c.parameters.P := by
  classical
  obtain ⟨c,mem,⟨e⟩⟩ := triangulation_coverage hn T
  have tree:=AssocDual.isTree hn T
  have vcard:=Fintype.card_congr e.toEquiv
  change Fintype.card (AssocDual.Face T)=Fintype.card ↥c.vertices at vcard
  rw [Fintype.card_coe,Code.vertices_card,AssocDual.face_count hn T] at vcard
  have dags:=AssocEnum.size_tri (by omega : 2≤n) T
  have W := three_path_count _ tree
  rw [←AssocDual.tripleClass_eq T 2] at W
  have F := four_path_count _ tree
  rw [←AssocDual.fourPaths_eq T] at F
  have B := branches_iso e
  rw [←AssocDual.native_stars hn T] at B
  refine ⟨c,mem,?_,B,?_,?_,?_⟩
  · change c.nodes - 1 = T.val.card
    omega
  · change c.layerPairs 3 / 2 = _
    rw [layerPairs_iso tree.connected e,W];omega
  · change c.layerPairs 4 / 2 = _
    rw [layerPairs_iso tree.connected e,F];omega
  · change _ ≤ c.layerPairs 5 / 2
    rw [layerPairs_iso tree.connected e]
    have := five_le_pairs hn T
    omega

end AssocTreeCode

#print axioms AssocTreeCode.parameters_cover
