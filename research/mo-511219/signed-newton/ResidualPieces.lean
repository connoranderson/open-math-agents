import ResidualConvolution
import SplitSupport

open Classical Finset OMA.S_mo_511219
namespace AssocCuts

noncomputable def profile {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : PowerSeries ℕ :=
  PowerSeries.mk (residual T S)

theorem profile_empty {n : ℕ} (T : Tri n) : profile T ∅=1 := by
  classical
  have same {V : Tri n} (h:T.val\V.val=∅) : V=T := by
    have sub:=sdiff_eq_empty_iff_subset.mp h
    apply Subtype.ext
    apply Subset.antisymm _ sub
    intro x hx
    by_contra miss
    obtain ⟨w,hw,c⟩:=T.prop.2.2 x (V.prop.1 x hx) miss
    exact V.prop.2.1 _ hx _ (sub hw) c
  apply PowerSeries.ext
  intro k
  rw [profile,PowerSeries.coeff_mk,PowerSeries.coeff_one,residual]
  by_cases zero : k=0
  · subst k
    have eq : {V : Tri n | residualProp T ∅ 0 V}={T} := by
      ext V
      constructor
      · exact fun h=>same h.2
      · intro h
        have eqV : V=T := h
        subst V
        exact ⟨⟨SimpleGraph.Reachable.refl T,SimpleGraph.dist_self⟩,by simp⟩
    simp [eq]
  · have eq : {V : Tri n | residualProp T ∅ k V}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro V h
      have eqV:=same h.2
      have z:=h.1.2
      rw [eqV,SimpleGraph.dist_self] at z
      exact zero z.symm
    simp [eq,zero]

theorem Cut.profile_product {n : ℕ} (C : Cut n) (A : Tri C.iSize) (B : Tri C.oSize)
    {S : Finset (Diag C.iSize)} {R : Finset (Diag C.oSize)} (hs : S⊆A.val) (hr : R⊆B.val) :
    profile (C.frame.equiv (A,B)).1 (C.frame.lifted S R)=profile A S*profile B R := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [profile,PowerSeries.coeff_mk] using C.residual_convolution A B S R hs hr k

structure Piece where
  size : ℕ
  root : Tri size

def Piece.rank (p : Piece) := p.root.val.card
noncomputable def Piece.disjointProfile (p : Piece) := profile p.root p.root.val

/-- Cutting every retained diagonal decomposes the profile for a prescribed
missing set into disjoint-target profiles on small polygons. -/
theorem resolve_profile (n : ℕ) (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) :
    ∃ps : List Piece,
      (∀p∈ps, 0<p.rank ∧ p.size=p.rank+3) ∧
      (ps.map Piece.rank).sum=S.card ∧
      profile T S=(ps.map Piece.disjointProfile).prod := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : S=∅
    · subst S
      exact ⟨[],by simp,by simp,by simp [profile_empty]⟩
    by_cases all : S=T.val
    · subst S
      have size:=AssocEnum.size_tri (by omega : 2≤n) T
      have positive:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      refine ⟨[⟨n,T⟩],?_,by simp [Piece.rank],by simp [Piece.disjointProfile]⟩
      intro p hp
      obtain rfl:=List.mem_singleton.mp hp
      exact ⟨positive,by dsimp [Piece.rank];omega⟩
    have absent : ∃e∈T.val,e∉S := by
      by_contra! h
      exact all (Subset.antisymm sub h)
    obtain ⟨e,he,kept⟩:=absent
    have ok:=T.prop.1 e he
    change e.1.val+2≤e.2.val ∧ ¬(e.1.val=0 ∧ e.2.val+1=n) at ok
    let C : Cut n:=⟨e.1,e.2,by omega⟩
    have core : C.chord=e:=rfl
    have wallT : C.frame.walls⊆T.val := by
      intro w hw
      rwa [((C.mem_walls _).mp hw).1,core]
    obtain ⟨⟨A,B⟩,glue⟩:=C.frame.equiv.surjective ⟨T,wallT⟩
    have root : (C.frame.equiv (A,B)).1=T := congrArg Subtype.val glue
    have rawroot : C.frame.joined A B=T.val := congrArg Subtype.val root
    have clear : Disjoint S C.frame.walls := by
      apply disjoint_left.mpr
      intro w ws ww
      exact kept ((((C.mem_walls _).mp ww).1.trans core) ▸ ws)
    obtain ⟨L,l,R,r,eq,sz⟩:=C.frame.split_support A B S (rawroot ▸ sub) clear
    have si : 3≤C.iSize ∧ C.iSize<n := by
      have := e.2.isLt
      dsimp [Cut.iSize,C];omega
    have so : 3≤C.oSize ∧ C.oSize<n := by
      have := e.2.isLt
      dsimp [Cut.oSize,Cut.gap,C];omega
    obtain ⟨lp,lg,ls,lf⟩:=ih C.iSize si.2 si.1 A L l
    obtain ⟨rp,rg,rs,rf⟩:=ih C.oSize so.2 so.1 B R r
    refine ⟨lp++rp,?_,?_,?_⟩
    · intro p hp;rcases List.mem_append.mp hp with hit|hit
      · exact lg p hit
      · exact rg p hit
    · simp only [List.map_append,List.sum_append,ls,rs,sz]
    · rw [←root,←eq,C.profile_product A B l r,lf,rf,List.map_append,List.prod_append]

end AssocCuts
#print axioms AssocCuts.resolve_profile
