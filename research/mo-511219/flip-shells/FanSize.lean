import Moves

/-! The greedy spoke-flip invariant identifies the number of diagonals in every polygon. -/
open OMA.S_mo_511219 EarDistance Finset
namespace AssocEnum

theorem fan_size {n : ℕ} [NeZero n] : (fan n).card=n-3 := by
  classical
  let back (i : ℕ) (hi : i∈range (n-3)) : Fin n × Fin n :=
    (0,⟨i+2,by have h := mem_range.mp hi;omega⟩)
  rw [←card_range (n-3)]
  refine card_bij' (fun e _ => e.2.val-2) back ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨_,⟨inc,edge⟩,zero⟩ := mem_filter.mp he
    exact mem_range.mpr (by have h := e.2.isLt;omega)
  · intro s hs
    have h := mem_range.mp hs
    apply mem_filter.mpr
    exact ⟨mem_univ _,⟨by change 0+2 ≤ s+2;omega,by change ¬(0=0 ∧ s+2+1=n);omega⟩,rfl⟩
  · intro e he
    obtain ⟨_,⟨inc,_⟩,zero⟩ := mem_filter.mp he
    apply Prod.ext
    · exact Fin.ext zero.symm
    · apply Fin.ext
      change e.2.val-2+2=e.2.val
      omega
  · intro s _
    change s+2-2=s
    omega

theorem size_tri {n : ℕ} (hn : 2≤n) (U : Tri n) : U.val.card=n-3 := by
  let _ : NeZero n := ⟨by omega⟩
  exact (uniform U).trans fan_size

end AssocEnum
#print axioms AssocEnum.size_tri
