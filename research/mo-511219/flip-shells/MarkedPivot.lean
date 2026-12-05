import Moves

/-! Existence of a flip at any marked diagonal: choose a crossing diagonal with
as few blocking diagonals as possible. A side of a crossing quadrilateral removes
a second blocker without introducing any new one. -/
open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem nearer_side {n : ℕ} {f z e : Fin n × Fin n} (fz : Crosses f z)
    (ef : Crosses e f) (ne : e≠z) :
    ∃ h,Crosses e h ∧ ¬Crosses h z ∧ ∀t,Crosses h t → Crosses f t ∨ Crosses z t := by
  have en : e≠f := by rintro rfl;simp [Crosses] at ef
  rcases f with ⟨a,c⟩
  rcases z with ⟨b,d⟩
  rcases fz with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · obtain ⟨h,side,_,_,_,safe,bound⟩:=separating_side ab bc cd e (.inl ef) en ne
    exact ⟨h,side,safe,bound⟩
  · obtain ⟨h,side,_,_,safe,_,bound⟩:=separating_side ba ad dc e (.inr ef) ne en
    exact ⟨h,side,safe,fun t ht=>(bound t ht).symm⟩

theorem alternative {n : ℕ} (U : Tri n) {e s : Fin n × Fin n} (ee : e∈U.val)
    (seed : Crosses e s) : ∃f,Crosses e f ∧ ∀z∈U.val,Crosses f z ↔ z=e := by
  classical
  let F:=(univ : Finset (Fin n × Fin n)).filter (Crosses e)
  let blocked (f : Fin n × Fin n) := U.val.filter (Crosses f)
  have non : F.Nonempty:=⟨s,mem_filter.mpr ⟨mem_univ _,seed⟩⟩
  obtain ⟨f,hf,minf⟩:=exists_min_image F (fun t=>(blocked t).card) non
  have ef:Crosses e f:=(mem_filter.mp hf).2
  refine ⟨f,ef,?_⟩
  intro z hz
  constructor
  · intro fz
    by_contra ze
    obtain ⟨h,eh,nhz,cover⟩:=nearer_side fz ef (Ne.symm ze)
    have hh : h∈F:=mem_filter.mpr ⟨mem_univ _,eh⟩
    have sub : blocked h⊂blocked f := by
      apply ssubset_iff_subset_ne.mpr
      constructor
      · intro t ht
        obtain ⟨inU,hit⟩:=mem_filter.mp ht
        exact mem_filter.mpr ⟨inU,(cover t hit).resolve_right (U.prop.2.1 z hz t inU)⟩
      · intro eq
        have bz : z∈blocked f:=mem_filter.mpr ⟨hz,fz⟩
        exact nhz (mem_filter.mp (eq ▸ bz : z∈blocked h)).2
    exact (Nat.not_lt_of_ge (minf h hh)) (card_lt_card sub)
  · rintro rfl
    exact ef.symm

def Flip {n : ℕ} (e : Fin n × Fin n) (U V : Tri n) : Prop :=
  e∈U.val ∧ ∃f,Crosses e f ∧ V.val=insert f (U.val.erase e)

theorem exists_flip {n : ℕ} (U : Tri n) {e s : Fin n × Fin n} (ee : e∈U.val)
    (seed : Crosses e s) : ∃V,Flip e U V := by
  obtain ⟨f,ef,conf⟩:=alternative U ee seed
  obtain ⟨V,_,hv⟩:=exact_swap U ee (valid_of_cross ef.symm) conf
  exact ⟨V,ee,f,ef,hv⟩

private theorem incident_noncross {n : ℕ} {j : Fin n} {f g : Fin n × Fin n}
    (fj : f.1=j ∨ f.2=j) (gj : g.1=j ∨ g.2=j) : ¬Crosses f g := by
  simp only [Crosses,Fin.lt_def,Fin.ext_iff] at *
  omega

theorem flip_unique_target {n : ℕ} {j l r : Fin n} (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    {U V W : Tri n} (mv : Flip (l,r) U V) (mw : Flip (l,r) U W) : V=W := by
  obtain ⟨_,f,ef,vEq⟩:=mv
  obtain ⟨_,g,eg,wEq⟩:=mw
  have fj:=(crosses_short j l r hl hr (valid_of_cross ef.symm)).mp ef
  have gj:=(crosses_short j l r hl hr (valid_of_cross eg.symm)).mp eg
  have fV : f∈V.val:=vEq ▸ mem_insert_self ..
  have fW : f∈W.val := by
    by_contra missing
    obtain ⟨t,tw,hit⟩:=W.prop.2.2 f (valid_of_cross ef.symm) missing
    rw [wEq] at tw
    rcases mem_insert.mp tw with rfl|rest
    · exact incident_noncross fj gj hit
    · exact V.prop.2.1 f fV t (vEq ▸ mem_insert_of_mem rest) hit
  apply equal_of_included
  intro t ht
  rw [vEq] at ht
  rcases mem_insert.mp ht with rfl|rest
  · exact fW
  · exact wEq ▸ mem_insert_of_mem rest

#print axioms alternative
#print axioms exists_flip
#print axioms flip_unique_target
end AssocMarked
