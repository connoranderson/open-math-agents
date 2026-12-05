import CutFix
import DissectionGraph
import ProjectedFlip

open Classical Finset OMA.S_mo_511219 AssocFar AssocMarked
namespace AssocCuts.Cut
variable {n : ℕ} (C : Cut n)

theorem metric_of_projections
    (P : Tri n → Tri C.iSize) (Q : Tri n → Tri C.oSize)
    (pval : ∀U, (P U).val=(U.val.image (fun d =>(C.inProj d.1,C.inProj d.2))).filter (IsDiag C.iSize))
    (qval : ∀U, (Q U).val=(U.val.image (fun d =>(C.outProj d.1,C.outProj d.2))).filter (IsDiag C.oSize))
    (A A' : Tri C.iSize) (B B' : Tri C.oSize) :
    (assoc n).edist (C.frame.equiv (A,B)).1 (C.frame.equiv (A',B')).1 =
      (assoc C.iSize).edist A A' + (assoc C.oSize).edist B B' := by
  let F (U : Tri n) := (P U, Q U)
  let H := (assoc C.iSize).boxProd (assoc C.oSize)
  have fix (A : Tri C.iSize) (B : Tri C.oSize) : F (C.frame.equiv (A,B)).1=(A,B) := by
    apply Prod.ext
    · exact Subtype.ext ((pval _).trans (C.in_fix A B))
    · exact Subtype.ext ((qval _).trans (C.out_fix A B))
  have step {U V} (edge : (assoc n).Adj U V) : H.Adj (F U) (F V) ∨ F U=F V := by
    have hn : 2≤n := by have := C.r.isLt;have := C.ordered;omega
    obtain ⟨e,_,g,_,sw⟩:=flip_of_adj hn edge
    have one:=projected_flip (fun d=>(C.inProj d.1,C.inProj d.2)) U V sw (P U) (P V) (pval U) (pval V)
    have two:=projected_flip (fun d=>(C.outProj d.1,C.outProj d.2)) U V sw (Q U) (Q V) (qval U) (qval V)
    rcases one with same|changeL <;> rcases two with eq|changeR
    · exact .inr (Prod.ext same eq)
    · exact .inl (SimpleGraph.boxProd_adj.mpr (.inr ⟨changeR.1,same⟩))
    · exact .inl (SimpleGraph.boxProd_adj.mpr (.inl ⟨changeL.1,eq⟩))
    · exact False.elim (C.exclusive_projections e g ⟨changeL.2,changeR.2⟩)
  apply le_antisymm (C.frame.ambient_edist_le A A' B B')
  have lo:=Frame.weak_edist F step (C.frame.equiv (A,B)).1 (C.frame.equiv (A',B')).1
  rw [fix,fix] at lo
  exact (SimpleGraph.edist_boxProd (G:=assoc C.iSize) (H:=assoc C.oSize) (A,B) (A',B')).symm.le.trans lo

end AssocCuts.Cut
#print axioms AssocCuts.Cut.metric_of_projections
