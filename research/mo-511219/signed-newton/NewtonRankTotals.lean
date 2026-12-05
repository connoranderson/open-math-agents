import NewtonRange
open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonFootprints
noncomputable section

theorem rank_totals {n} (hn:3≤n) (T:Tri n) (k:ℕ) :
    moment T k T.val=∑r∈range (k+2),∑S∈ClusterSizes.family T r,contribution T k S :=by
  classical
  let F:=T.val.powerset
  let G:=ClusterSizes.family T
  have support (S) (hs:S∈F) : contribution T k S=
      ∑r∈range (k+2),if S∈G r then contribution T k S else 0 :=by
    have sub:=mem_powerset.mp hs
    by_cases ep:S=∅
    · subst S;simp [zero_contribution (by omega : 2≤n)]
    by_cases con:linked T S
    case neg =>
      rw [contribution_unlinked hn T S sub (nonempty_iff_ne_empty.mpr ep) con k]
      simp
    by_cases large:k+1<S.card
    · rw [show contribution T k S=0 from moment_rank (by omega) T k S large];simp
    have sr:S.card∈range (k+2):=mem_range.mpr (by omega)
    rw [sum_eq_single S.card]
    · rw [if_pos (show S∈G S.card from mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,rfl⟩,con⟩)]
    · intro j _ ne
      rw [if_neg];intro h;exact ne (mem_powersetCard.mp (mem_filter.mp h).1).2.symm
    · intro off;exact (off sr).elim
  have e: (∑S∈F,contribution T k S)=moment T k T.val:=BooleanDiff.inversion _ _
  rw [←e,sum_congr rfl support,sum_comm]
  apply sum_congr rfl
  intro r _
  rw [←sum_filter]
  have same:F.filter (fun S=>S∈G r)=G r:=by
    ext S;exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨mem_powerset.mpr
      (mem_powersetCard.mp (mem_filter.mp h).1).1,h⟩⟩
  rw [same]

theorem support_upper {n} (hn:3≤n) (T:Tri n) (r:ℕ) (w:ℤ)
    (bound:∀U:Tri (r+3),contribution U 5 U.val≤w) :
    ∑S∈ClusterSizes.family T r,contribution T 5 S≤(ClusterSizes.family T r).card*w :=by
  have point (S) (hs:S∈ClusterSizes.family T r) : contribution T 5 S≤w:=by
    obtain ⟨mk,con⟩:=mem_filter.mp hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp mk
    obtain ⟨m,U,f,dim,lab,model⟩:=connected_model n hn T S sub con
    rw [sz] at dim;subst m
    rw [←lab,model_contribution model Subset.rfl];exact bound U
  simpa [nsmul_eq_mul] using sum_le_sum point

end
end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.rank_totals
