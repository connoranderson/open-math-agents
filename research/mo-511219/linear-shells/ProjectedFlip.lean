import CleanGeometry

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace AssocFar

private theorem image_delta {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α→β) (valid : β→Prop) [DecidablePred valid] (U V : Finset α) {e g : α}
    (sw : V=insert g (U.erase e)) :
    (U.image f).filter valid \ (V.image f).filter valid ⊆ {f e} ∧
    (V.image f).filter valid \ (U.image f).filter valid ⊆ {f g} := by
  constructor
  · intro x hx
    obtain ⟨old,missing⟩:=mem_sdiff.mp hx
    obtain ⟨im,ok⟩:=mem_filter.mp old
    obtain ⟨a,ha,rfl⟩:=mem_image.mp im
    by_contra no
    have ae : a≠e := fun z=>no (z ▸ mem_singleton_self _)
    exact missing (mem_filter.mpr ⟨mem_image_of_mem _ (sw ▸ mem_insert_of_mem (mem_erase.mpr ⟨ae,ha⟩)),ok⟩)
  · intro x hx
    obtain ⟨old,missing⟩:=mem_sdiff.mp hx
    obtain ⟨im,ok⟩:=mem_filter.mp old
    obtain ⟨a,ha,rfl⟩:=mem_image.mp im
    rw [sw] at ha
    rcases mem_insert.mp ha with rfl|h
    · exact mem_singleton_self _
    · exact False.elim (missing (mem_filter.mpr ⟨mem_image_of_mem _ (mem_of_mem_erase h),ok⟩))

/-- A changed valid image of a single flip has the two images as its crossing diagonals. -/
theorem projected_flip {n m : ℕ} (f : Diag n → Diag m) (U V : Tri n) {e g : Diag n}
    (sw : V.val=insert g (U.val.erase e)) (P Q : Tri m)
    (hp : P.val=(U.val.image f).filter (IsDiag m)) (hq : Q.val=(V.val.image f).filter (IsDiag m)) :
    P=Q ∨ ((assoc m).Adj P Q ∧ Crosses (f e) (f g)) := by
  classical
  by_cases eq : P=Q
  · exact .inl eq
  right
  obtain ⟨old,new⟩:=image_delta f (IsDiag m) U.val V.val sw
  rw [←hp,←hq] at old new
  have missing : ∃x∈P.val,x∉Q.val := by
    by_contra! n
    apply eq
    apply Subtype.ext
    apply Subset.antisymm n
    intro z hz
    by_contra no
    obtain ⟨b,hb,cb⟩:=P.prop.2.2 z (Q.prop.1 z hz) no
    exact Q.prop.2.1 z hz b (n b hb) cb
  obtain ⟨x,hx,no⟩:=missing
  have xeq:=mem_singleton.mp (old (mem_sdiff.mpr ⟨hx,no⟩))
  obtain ⟨y,hy,xy⟩:=Q.prop.2.2 x (P.prop.1 x hx) no
  have yn : y∉P.val := fun yp=>P.prop.2.1 x hx y yp xy
  have yeq:=mem_singleton.mp (new (mem_sdiff.mpr ⟨hy,yn⟩))
  have singleton : P.val\Q.val={f e}:=eq_of_subset_of_card_le old (by
    rw [card_singleton]
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩)
  refine ⟨(SimpleGraph.fromRel_adj ..).mpr ⟨eq,Or.inl (by rw [singleton,card_singleton])⟩,?_⟩
  exact xeq ▸ yeq ▸ xy

end AssocFar
#print axioms AssocFar.projected_flip
