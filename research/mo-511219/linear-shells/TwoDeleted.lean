import FourChordSeparator
import DeletedDistance
open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem adj_of_deleted_one {n : ℕ} {U V : Tri n} (one : (U.val \ V.val).card=1) :
    (assoc n).Adj U V := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by rintro rfl;simp at one,Or.inl one⟩

private theorem improve {n : ℕ} {U V : Tri n} {a b f : Fin n × Fin n}
    (h2 : (U.val \ V.val).card=2) (old : U.val \ V.val={a,b}) (fresh : f∈V.val \ U.val)
    (miss : ¬Crosses f b) : ∃W,(assoc n).Adj U W ∧ (assoc n).Adj W V := by
  classical
  obtain ⟨fv,fu⟩:=mem_sdiff.mp fresh
  have auv : a∈U.val \ V.val := old ▸ mem_insert_self ..
  have only (z) (zu : z∈U.val) (hit : Crosses f z) : z=a := by
    have zv : z∉V.val := fun zv=>V.prop.2.1 _ fv _ zv hit
    have pair : z∈({a,b} : Finset _) := old ▸ mem_sdiff.mpr ⟨zu,zv⟩
    rcases mem_insert.mp pair with e|sec
    · exact e
    · exact False.elim (miss (mem_singleton.mp sec ▸ hit))
  obtain ⟨z,zu,hit⟩:=U.prop.2.2 f (V.prop.1 _ fv) fu
  have fa : Crosses f a := only z zu hit ▸ hit
  obtain ⟨W,adj,rep⟩:=exact_swap U (mem_sdiff.mp auv).1 (V.prop.1 _ fv)
    (fun z h=>⟨only z h,fun e=>e ▸ fa⟩)
  have del : W.val \ V.val=(U.val \ V.val).erase a := by
    ext t
    rw [rep]
    simp only [mem_sdiff,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl|⟨ne,tu⟩,tv⟩
      · exact (tv fv).elim
      · exact ⟨ne,tu,tv⟩
    · rintro ⟨ne,tu,tv⟩
      exact ⟨.inr ⟨ne,tu⟩,tv⟩
  exact ⟨W,adj,adj_of_deleted_one (by rw [del,card_erase_of_mem auv,h2])⟩

/-- Two triangulations with exactly two missing diagonals differ by two successive flips. -/
theorem two_deleted_path {n : ℕ} (hn : 2≤n) {U V : Tri n} (h2 : (U.val \ V.val).card=2) :
    ∃W,(assoc n).Adj U W ∧ (assoc n).Adj W V := by
  classical
  have sz:=(AssocEnum.size_tri hn U).trans (AssocEnum.size_tri hn V).symm
  obtain ⟨e,h,eh,old⟩:=card_eq_two.mp h2
  obtain ⟨f,g,fg,newD⟩:=card_eq_two.mp ((card_sdiff_comm sz).symm.trans h2)
  have euv : e∈U.val \ V.val := old ▸ mem_insert_self ..
  have huv : h∈U.val \ V.val := old ▸ mem_insert_of_mem (mem_singleton_self _)
  have fvu : f∈V.val \ U.val := newD ▸ mem_insert_self ..
  have gvu : g∈V.val \ U.val := newD ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨eu,_⟩:=mem_sdiff.mp euv
  obtain ⟨hu,_⟩:=mem_sdiff.mp huv
  obtain ⟨fv,_⟩:=mem_sdiff.mp fvu
  obtain ⟨gv,_⟩:=mem_sdiff.mp gvu
  by_contra no
  have both (t) (tv : t∈V.val \ U.val) : Crosses e t ∧ Crosses h t := by
    constructor
    · by_contra nh
      exact no (improve h2 (old.trans (Finset.pair_comm _ _)) tv (fun hit=>nh hit.symm))
    · by_contra nh
      exact no (improve h2 old tv (fun hit=>nh hit.symm))
  obtain ⟨ef,hf⟩:=both f fvu
  obtain ⟨eg,hg⟩:=both g gvu
  obtain ⟨s,⟨cut,sf,sg,nf,ng⟩,cover⟩:=four_chord_separator eh fg
    (U.prop.2.1 _ eu _ hu) (V.prop.2.1 _ fv _ gv) ef eg hf hg
  have su : s∉U.val := fun hs=>cut.elim (U.prop.2.1 _ eu _ hs) (U.prop.2.1 _ hu _ hs)
  have sv : s∉V.val := by
    intro live
    have p : s∈({f,g} : Finset _) := newD ▸ mem_sdiff.mpr ⟨live,su⟩
    exact (mem_insert.mp p).elim nf (fun t=>ng (mem_singleton.mp t))
  have valid : IsDiag n s:=cut.elim (fun h=>valid_of_cross h.symm) (fun h=>valid_of_cross h.symm)
  obtain ⟨z,zv,hit⟩:=V.prop.2.2 s valid sv
  by_cases zu : z∈U.val
  · exact (cover z hit).elim (U.prop.2.1 _ eu _ zu) (fun r=>r.elim (U.prop.2.1 _ hu _ zu)
      (fun p=>p.elim (V.prop.2.1 _ fv _ zv) (V.prop.2.1 _ gv _ zv)))
  · have p : z∈({f,g} : Finset _) := newD ▸ mem_sdiff.mpr ⟨zv,zu⟩
    rcases mem_insert.mp p with rfl|sec
    · exact sf hit.symm
    · exact sg (mem_singleton.mp sec ▸ hit.symm)

/-- At distances at most three, each step of a geodesic removes a distinct original diagonal. -/
theorem deleted_eq_of_dist_le_three {n : ℕ} (hn : 2≤n) {U V : Tri n} (reach : (assoc n).Reachable U V)
    (bound : (assoc n).dist U V≤3) : (U.val \ V.val).card=(assoc n).dist U V := by
  have le:=deleted_le_dist hn reach
  by_contra no
  have small : (U.val \ V.val).card≤2 := by omega
  interval_cases k : (U.val \ V.val).card
  · have sub:=Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp k)
    have eq:=equal_of_included U V sub
    subst V;simp at no
  · have eq:=SimpleGraph.dist_eq_one_iff_adj.mpr (adj_of_deleted_one k)
    omega
  · obtain ⟨W,a,b⟩:=two_deleted_path hn k
    have leng:=(assoc n).dist_le (SimpleGraph.Walk.cons a (.cons b .nil))
    simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil] at leng
    omega

#print axioms two_deleted_path
#print axioms deleted_eq_of_dist_le_three
end AssocMarked
