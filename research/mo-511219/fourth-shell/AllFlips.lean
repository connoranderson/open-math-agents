import MarkedPivot
import FanSize
open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem crossing_seed {n : ℕ} {e : Fin n × Fin n} (he : IsDiag n e) :
    ∃s,Crosses e s := by
  rcases e with ⟨a,b⟩
  change a.val+2≤b.val ∧ ¬(a.val=0 ∧ b.val+1=n) at he
  let u : Fin n := ⟨a.val+1,by omega⟩
  by_cases last : b.val+1=n
  · let v : Fin n := ⟨a.val-1,by omega⟩
    refine ⟨(v,u),Or.inr ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def,u,v] <;> omega
  · let v : Fin n := ⟨b.val+1,by omega⟩
    refine ⟨(u,v),Or.inl ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def,u,v] <;> omega

theorem flip_at {n : ℕ} (U : Tri n) {e} (ee : e∈U.val) : ∃V,Flip e U V := by
  obtain ⟨s,h⟩:=crossing_seed (U.prop.1 e ee)
  exact exists_flip U ee h

private theorem exclusive {n : ℕ} {e f : Fin n × Fin n} {U V : Tri n}
    (vEq : V.val=insert f (U.val.erase e)) (ef : Crosses e f) (z) (hz : z∈U.val) :
    Crosses f z ↔ z=e := by
  constructor
  · intro hit
    by_contra ne
    exact V.prop.2.1 f (vEq ▸ mem_insert_self ..) z
      (vEq ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne,hz⟩)) hit
  · rintro rfl;exact ef.symm

theorem flip_deterministic {n : ℕ} {e : Fin n × Fin n} {U V W : Tri n}
    (mv : Flip e U V) (mw : Flip e U W) : V=W := by
  obtain ⟨ee,f,ef,vEq⟩:=mv
  obtain ⟨_,g,eg,wEq⟩:=mw
  have fg : g=f := by
    by_contra ne
    obtain ⟨h,gh,he,nhe,cover⟩:=barrier ef eg.symm ne
    have hin : h∈U.val := by
      by_contra miss
      obtain ⟨z,zu,cross⟩:=U.prop.2.2 h (valid_of_cross gh.symm) miss
      rcases cover z cross with ez|fz
      · exact U.prop.2.1 _ ee _ zu ez
      · exact nhe ((exclusive vEq ef z zu).mp fz ▸ cross)
    exact he ((exclusive wEq eg h hin).mp gh)
  apply Subtype.ext
  rw [vEq,wEq,fg]

private theorem flip_diff {n : ℕ} {e : Fin n × Fin n} {U V : Tri n} (mv : Flip e U V) :
    U.val \ V.val = {e} := by
  obtain ⟨ee,f,ef,vEq⟩:=mv
  have ne : e≠f := by rintro rfl;simp [Crosses] at ef
  ext z
  by_cases ze : z=e
  · subst z;simp [vEq,ee,ne]
  · simp [vEq,ze];tauto

theorem flip_adj {n : ℕ} {e : Fin n × Fin n} {U V : Tri n} (mv : Flip e U V) :
    (assoc n).Adj U V := by
  have hd:=flip_diff mv
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_,Or.inl ?_⟩
  · rintro rfl;simp at hd
  · rw [hd,card_singleton]

theorem flip_of_adj {n : ℕ} (hn : 2≤n) {U V : Tri n} (ad : (assoc n).Adj U V) :
    ∃e,Flip e U V := by
  classical
  have eqc : U.val.card=V.val.card := (AssocEnum.size_tri hn U).trans (AssocEnum.size_tri hn V).symm
  have symm:=card_sdiff_comm eqc
  have one : (U.val \ V.val).card=1 := by
    obtain ⟨_,h|h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp ad <;> change _=1 at h <;> omega
  obtain ⟨e,he⟩:=card_eq_one.mp one
  obtain ⟨f,hf⟩:=card_eq_one.mp (show (V.val \ U.val).card=1 by omega)
  have ⟨eu,ev⟩:=mem_sdiff.mp (he ▸ mem_singleton_self e : e∈U.val \ V.val)
  have ⟨fv,fu⟩:=mem_sdiff.mp (hf ▸ mem_singleton_self f : f∈V.val \ U.val)
  have keep {z} (zu : z∈U.val) (ne : z≠e) : z∈V.val := by
    by_contra miss
    exact ne (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨zu,miss⟩))
  obtain ⟨z,zu,fz⟩:=U.prop.2.2 f (V.prop.1 f fv) fu
  have ze : z=e := by by_contra ne;exact V.prop.2.1 _ fv _ (keep zu ne) fz
  refine ⟨e,eu,f,ze ▸ fz.symm,?_⟩
  ext z
  constructor
  · intro ind
    by_cases oldu : z∈U.val
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h=>ev (h ▸ ind),oldu⟩)
    · exact mem_insert.mpr (.inl (mem_singleton.mp (hf ▸ mem_sdiff.mpr ⟨ind,oldu⟩)))
  · intro ind
    rcases mem_insert.mp ind with rfl|old
    · exact fv
    · exact keep (mem_of_mem_erase old) (mem_erase.mp old).1

theorem neighbors_count {n : ℕ} (hn : 2≤n) (U : Tri n) :
    (Set.ncard {V : Tri n | (assoc n).Adj U V})=n-3 := by
  classical
  rw [←AssocEnum.size_tri hn U,←Set.ncard_coe_finset]
  symm
  let go (e) (he : e∈(U.val : Set (Fin n × Fin n))) := choose (flip_at U he)
  have mv (e) (he) : Flip e U (go e he) := choose_spec (flip_at U he)
  apply Set.ncard_congr go
  · intro e he;exact flip_adj (mv e he)
  · intro e f he hf eq
    have de:=flip_diff (mv e he)
    have df:=flip_diff (mv f hf)
    rw [eq] at de
    exact singleton_inj.mp (de.symm.trans df)
  · intro V adj
    obtain ⟨e,step⟩:=flip_of_adj hn adj
    exact ⟨e,step.1,flip_deterministic (mv e step.1) step⟩

#print axioms neighbors_count
end AssocMarked
