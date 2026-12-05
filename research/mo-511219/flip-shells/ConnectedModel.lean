import LabeledPieces

open Classical Finset OMA.S_mo_511219 AssocFar
namespace AssocCuts

/-- Every connected set of r marked diagonals is represented on one
(r+3)-gon, simultaneously for its conflict graph and the exact metric
profile of every subset of its labels. -/
theorem connected_model (n : ℕ) (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (conn : linked T S) :
    ∃m,∃U : Tri m,∃f : Diag m ↪ Diag n,
      m=S.card+3 ∧ U.val.map f=S ∧ FaceModel T U f := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases all : S=T.val
    · subst S
      have rank:=AssocEnum.size_tri (by omega : 2≤n) T
      refine ⟨n,T,Function.Embedding.refl _,by omega,by simp,?_⟩
      exact ⟨fun _ h=>h,fun _ _ _ _=>Iff.rfl,fun _ _=>by simp⟩
    have absent : ∃e∈T.val,e∉S := by
      by_contra! h;exact all (Subset.antisymm sub h)
    obtain ⟨e,he,kept⟩:=absent
    have ok:=T.prop.1 e he
    change e.1.val+2≤e.2.val ∧ ¬(e.1.val=0 ∧ e.2.val+1=n) at ok
    let C : Cut n:=⟨e.1,e.2,by omega⟩
    have core : C.chord=e:=rfl
    have wallT : C.frame.walls⊆T.val := by
      intro w hw;rwa [((C.mem_walls _).mp hw).1,core]
    obtain ⟨⟨A,B⟩,glue⟩:=C.frame.equiv.surjective ⟨T,wallT⟩
    have root : (C.frame.equiv (A,B)).1=T := congrArg Subtype.val glue
    have rawroot : C.frame.joined A B=T.val := congrArg Subtype.val root
    have clear : Disjoint S C.frame.walls := by
      apply disjoint_left.mpr
      intro w ws ww
      exact kept ((((C.mem_walls _).mp ww).1.trans core) ▸ ws)
    obtain ⟨L,l,R,r,eq,sz⟩:=C.frame.split_support A B S (rawroot ▸ sub) clear
    have si : 3≤C.iSize ∧ C.iSize<n := by
      have := e.2.isLt;dsimp [Cut.iSize,C];omega
    have so : 3≤C.oSize ∧ C.oSize<n := by
      have := e.2.isLt;dsimp [Cut.oSize,Cut.gap,C];omega
    let f:=lift C.inside
    let g:=lift C.outside
    have dis : Disjoint (L.map f) (R.map g) := by
      apply disjoint_left.mpr
      intro z zl zr
      obtain ⟨x,hx,rfl⟩:=mem_map.mp zl
      obtain ⟨y,hy,e⟩:=mem_map.mp zr
      exact C.frame.disjoint x (A.prop.1 _ (l hx)) y (B.prop.1 _ (r hy)) e.symm
    have separated : ¬(L.Nonempty ∧ R.Nonempty) := by
      rintro ⟨lp,rp⟩
      obtain ⟨p,hp,q,hq,c⟩:=conn.2 _ _ eq dis lp.map rp.map
      obtain ⟨x,hx,rfl⟩:=mem_map.mp hp
      obtain ⟨y,hy,rfl⟩:=mem_map.mp hq
      rw [←root] at c
      exact C.frame.inter_side_clear A B (l hx) (r hy) c
    by_cases re : R=∅
    · have seq : L.map f=S := by
        change L.map (lift C.frame.left)=S
        simpa only [Frame.lifted,re,map_empty,union_empty] using eq
      have model : FaceModel T A f := root ▸ C.model_left A B
      obtain ⟨m,U,v,dim,full,child⟩:=ih C.iSize si.2 si.1 A L l (model.linked_of_map l (seq.symm ▸ conn))
      refine ⟨m,U,v.trans f,?_,?_,model.trans child⟩
      · simpa only [←seq,card_map] using dim
      · rw [←map_map,full,seq]
    · have le : L=∅ := by
        by_contra nl
        exact separated ⟨nonempty_iff_ne_empty.mpr nl,nonempty_iff_ne_empty.mpr re⟩
      have seq : R.map g=S := by
        change R.map (lift C.frame.right)=S
        simpa only [Frame.lifted,le,map_empty,empty_union] using eq
      have model : FaceModel T B g := root ▸ C.model_right A B
      obtain ⟨m,U,v,dim,full,child⟩:=ih C.oSize so.2 so.1 B R r (model.linked_of_map r (seq.symm ▸ conn))
      refine ⟨m,U,v.trans g,?_,?_,model.trans child⟩
      · simpa only [←seq,card_map] using dim
      · rw [←map_map,full,seq]

end AssocCuts
#print axioms AssocCuts.connected_model
