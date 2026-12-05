import ModelStats
import Mathlib.Data.Finset.Preimage

open Classical Finset OMA.S_mo_511219 AssocFar
namespace AssocCuts

def atomicFace {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : Prop :=
  ∃m,∃U : Tri m,∃f : Diag m ↪ Diag n,m=S.card+3 ∧ U.val.map f=S ∧ FaceModel T U f

def splitFace {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : Prop :=
  ∃L R : Finset (Diag n),L∪R=S ∧ Disjoint L R ∧ L.Nonempty ∧ R.Nonempty ∧
    ∀A⊆L,∀B⊆R,profile T (A∪B)=profile T A*profile T B

private theorem push_dichotomy {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n}
    (model : FaceModel T U f) {S : Finset (Diag m)} (sub : S⊆U.val)
    (h : atomicFace U S ∨ splitFace U S) :
    atomicFace T (S.map f) ∨ splitFace T (S.map f) := by
  classical
  rcases h with ⟨m,V,g,sz,labels,v⟩|⟨L,R,eq,dis,ln,rn,prod⟩
  · exact .inl ⟨m,V,g.trans f,by simpa only [card_map] using sz,by rw [←map_map,labels],model.trans v⟩
  · refine .inr ⟨L.map f,R.map f,by rw [←map_union,eq],(disjoint_map _).mpr dis,ln.map,rn.map,?_⟩
    intro A hA B hB
    obtain ⟨X,x,rfl⟩:=subset_map_iff.mp hA
    obtain ⟨Y,y,rfl⟩:=subset_map_iff.mp hB
    have xs : X⊆U.val:=x.trans (subset_union_left.trans (eq ▸ sub))
    have ys : Y⊆U.val:=y.trans (subset_union_right.trans (eq ▸ sub))
    rw [←map_union,model.prof _ (union_subset xs ys),model.prof _ xs,model.prof _ ys,prod _ x _ y]

theorem face_dichotomy (n : ℕ) (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (nonempty : S.Nonempty) : atomicFace T S ∨ splitFace T S := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases all : S=T.val
    · subst S
      have rank:=AssocEnum.size_tri (by omega : 2≤n) T
      exact .inl ⟨n,T,Function.Embedding.refl _,by omega,by simp,
        ⟨fun _ h=>h,fun _ _ _ _=>Iff.rfl,fun _ _=>by simp⟩⟩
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
    obtain ⟨L,l,R,r,eq,_⟩:=C.frame.split_support A B S (rawroot ▸ sub) clear
    have si : 3≤C.iSize ∧ C.iSize<n := by
      have := e.2.isLt;dsimp [Cut.iSize,C];omega
    have so : 3≤C.oSize ∧ C.oSize<n := by
      have := e.2.isLt;dsimp [Cut.oSize,Cut.gap,C];omega
    let f:=lift C.inside
    let g:=lift C.outside
    have leftModel : FaceModel T A f := root ▸ C.model_left A B
    have rightModel : FaceModel T B g := root ▸ C.model_right A B
    change L.map f∪R.map g=S at eq
    by_cases ln : L.Nonempty
    · by_cases rn : R.Nonempty
      · refine .inr ⟨L.map f,R.map g,eq,?_,ln.map,rn.map,?_⟩
        · apply disjoint_left.mpr
          intro z zl zr
          obtain ⟨x,hx,rfl⟩:=mem_map.mp zl
          obtain ⟨y,hy,e⟩:=mem_map.mp zr
          exact C.frame.disjoint x (A.prop.1 _ (l hx)) y (B.prop.1 _ (r hy)) e.symm
        · intro P hp Q hq
          obtain ⟨X,x,rfl⟩:=subset_map_iff.mp hp
          obtain ⟨Y,y,rfl⟩:=subset_map_iff.mp hq
          rw [leftModel.prof _ (x.trans l),rightModel.prof _ (y.trans r)]
          exact root ▸ C.profile_product A B (x.trans l) (y.trans r)
      · have re := not_nonempty_iff_eq_empty.mp rn
        rw [re,map_empty,union_empty] at eq
        exact eq ▸ push_dichotomy leftModel l (ih _ si.2 si.1 A L l ln)
    · have le := not_nonempty_iff_eq_empty.mp ln
      rw [le,map_empty,empty_union] at eq
      exact eq ▸ push_dichotomy rightModel r (ih _ so.2 so.1 B R r (map_nonempty.mp (eq.symm ▸ nonempty)))

end AssocCuts
#print axioms AssocCuts.face_dichotomy
