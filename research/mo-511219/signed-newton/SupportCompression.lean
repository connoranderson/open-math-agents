import ShapeRelabel
open Finset
namespace ShapeLookup
variable {α : Type*} [DecidableEq α]

theorem linked_vertices (M : Finset (Finset α)) (edges : ∀p∈M,p.card=2) (connected : linked M) :
    (M.biUnion id).card≤M.card+1 := by
  classical
  have grow (L : Finset (Finset α)) (sub : L⊆M) (ne : L.Nonempty) (bound : (L.biUnion id).card≤L.card+1) :
      (M.biUnion id).card≤M.card+1 := by
    generalize hrest : (M\L).card=k
    induction k using Nat.strong_induction_on generalizing L with
    | h k ih =>
      by_cases same : L=M
      · simpa only [same] using bound
      have rest : (M\L).Nonempty:=sdiff_nonempty.mpr (fun back=>same (Subset.antisymm sub back))
      obtain ⟨a,la,b,mb,v,hv⟩:=connected.2 L (mem_powerset.mpr sub) ne rest
      have bm:=(mem_sdiff.mp mb).1
      have bl:=(mem_sdiff.mp mb).2
      have cap:=card_union_add_card_inter b (L.biUnion id)
      have shared : (b∩L.biUnion id).Nonempty := ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).2,mem_biUnion.mpr ⟨a,la,(mem_inter.mp hv).1⟩⟩⟩
      have positive:=card_pos.mpr shared
      have size:=edges b bm
      have lift : ((insert b L).biUnion id).card≤(insert b L).card+1 := by
        rw [biUnion_insert,id_eq,card_insert_of_notMem bl];omega
      have rest' : (M\insert b L).card<k := by
        rw [←hrest]
        apply card_lt_card
        apply ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset_sdiff_right M (subset_insert ..),?_⟩
        intro eq
        have bm' := eq.symm ▸ mb
        exact (mem_sdiff.mp bm').2 (mem_insert_self b L)
      exact ih _ rest' (insert b L) (insert_subset bm sub) (insert_nonempty ..) lift rfl
  obtain ⟨p,hp⟩:=connected.1
  exact grow {p} (singleton_subset_iff.mpr hp) (singleton_nonempty _) (by simp [edges p hp])

theorem triple_vertices (M : Finset (Finset α)) (edges : ∀p∈M,p.card=2) (size : M.card=3)
    (pos : 0 < meetCount M) : (M.biUnion id).card≤5 := by
  classical
  obtain ⟨P,hP⟩:=card_pos.mp pos
  obtain ⟨p,set⟩:=mem_filter.mp hP
  obtain ⟨a,ha,b,hb,ne,v,hv⟩:=set
  have am:=(mem_powersetCard.mp p).1 ha
  have bm:=(mem_powersetCard.mp p).1 hb
  have sub : {a,b}⊆M:=insert_subset am (singleton_subset_iff.mpr bm)
  have delta : (M\{a,b}).card=1:=by rw [card_sdiff_of_subset sub,size,card_pair ne]
  obtain ⟨c,hc⟩:=card_eq_one.mp delta
  have eq : M={a,b}∪{c} := by rw [←hc,union_sdiff_of_subset sub]
  have cm : c∈M:=eq ▸ mem_union_right _ (mem_singleton_self _)
  have uv:=card_union_add_card_inter a b
  have meet:=card_pos.mpr (show (a∩b).Nonempty from ⟨v,hv⟩)
  have ea:=edges a am
  have eb:=edges b bm
  have ec:=edges c cm
  have add:=card_union_le (a∪b) c
  rw [eq,union_biUnion,biUnion_insert,singleton_biUnion,singleton_biUnion]
  change (a∪b∪c).card≤5
  omega

theorem compressed (M : Finset (Finset α)) (edges : ∀p∈M,p.card=2) (bound : (M.biUnion id).card≤5) :
    ∃N : Finset (Finset (Fin 5)),(∀p∈N,p.card=2) ∧ N.card=M.card ∧ meetCount N=meetCount M ∧
      (linked N ↔ linked M) ∧ (path3 N ↔ path3 M) ∧ (path4 N ↔ path4 M) := by
  classical
  let V:=M.biUnion id
  let f : (↥V) ↪ α:=Function.Embedding.subtype _
  have un : (univ : Finset (↥V)).map f=V := by ext x;simp [f]
  have cover : M⊆((univ : Finset (↥V)).powerset).map (mapSet f) := by
    intro p hp
    have ps : p⊆(univ : Finset (↥V)).map f := by
      rw [un];exact fun x hx=>mem_biUnion.mpr ⟨p,hp,hx⟩
    obtain ⟨q,hq,qe⟩:=subset_map_iff.mp ps
    exact mem_map.mpr ⟨q,mem_powerset.mpr hq,qe.symm⟩
  obtain ⟨K,_,eq⟩:=subset_map_iff.mp cover
  have small : Fintype.card ↥V≤Fintype.card (Fin 5) := by simpa only [Fintype.card_coe,Fintype.card_fin] using bound
  let g : ↥V ↪ Fin 5:=Classical.choice (Function.Embedding.nonempty_of_card_le small)
  refine ⟨K.map (mapSet g),?_,by rw [eq,card_map,card_map],by rw [eq,count_map,count_map],
    by rw [eq,linked_map,linked_map],by rw [eq,path3_map,path3_map],by rw [eq,path4_map,path4_map]⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_map.mp hp
  have ok:=edges (q.map f) (eq ▸ mem_map_of_mem _ hq)
  simpa only [mapSet_apply,card_map] using ok

theorem support3 (M : Finset (Finset α)) (p : path3 M) : (M.biUnion id).card≤5 := by
  obtain ⟨a,b,c,d,_,rfl⟩:=p
  have small : (({{a,b},{b,c},{c,d}} : Finset (Finset α)).biUnion id)⊆{a,b,c,d} := by
    intro x h
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,mem_insert,mem_singleton] at h ⊢
    tauto
  exact (card_le_card small).trans (card_le_four.trans (by decide))
theorem support4 (M : Finset (Finset α)) (p : path4 M) : (M.biUnion id).card≤5 := by
  obtain ⟨a,b,c,d,e,_,rfl⟩:=p
  have small : (({{a,b},{b,c},{c,d},{d,e}} : Finset (Finset α)).biUnion id)⊆{a,b,c,d,e} := by
    intro x h
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,mem_insert,mem_singleton] at h ⊢
    tauto
  exact (card_le_card small).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_four))

end ShapeLookup
#print axioms ShapeLookup.compressed
