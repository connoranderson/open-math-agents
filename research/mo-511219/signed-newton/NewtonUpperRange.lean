import NewtonRankTotals
import NewtonPathBudget
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonPolymer
namespace PolygonShell.NewtonFootprints
open ClusterSizes PolygonShell.Fifth
noncomputable section

theorem upper13583 {n} (hn:3≤n) (T:Tri n) (rank:3≤T.val.card)
    (a1:∀U:Tri 4,contribution U 5 U.val≤1) (a2:∀U:Tri 5,contribution U 5 U.val≤2)
    (a3:∀U:Tri 6,contribution U 5 U.val≤147) (a4:∀U:Tri 7,contribution U 5 U.val≤312)
    (a5:∀U:Tri 8,contribution U 5 U.val≤30)
    (a6:∀U:Tri 9,contribution U 5 U.val≤18+(if h U U.val=5 then 234 else 0)) :
    moment T 5 T.val≤13583*(T.val.card:ℤ) := by
  obtain ⟨g4,g5,g6,paths⟩:=short_populations hn T rank
  have a (S) (hs:S∈family T 6) :
      contribution T 5 S≤18+(if h T S=5 then 234 else 0) :=by
    obtain ⟨mk,con⟩:=mem_filter.mp hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp mk
    obtain ⟨m,U,f,dim,lab,model⟩:=connected_model n hn T S sub con
    obtain rfl : m=9:=by omega
    rw [←lab,model_contribution model Subset.rfl,model.h_eq Subset.rfl]
    exact a6 U
  have s6:=sum_le_sum a
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at s6
  have classEq : (family T 6).filter (fun S=>h T S=5)=
      (T.val.powersetCard 6).filter (fun S=>linked T S ∧ h T S=5):=by ext S;simp [family,and_assoc]
  rw [classEq] at s6
  change (∑S∈family T 6,contribution T 5 S) ≤ _+(connectedClass T 6 5:ℤ)*234 at s6
  have s1:=support_upper hn T 1 1 a1
  have s2:=support_upper hn T 2 2 a2
  have s3:=support_upper hn T 3 147 a3
  have s4:=support_upper hn T 4 312 a4
  have s5:=support_upper hn T 5 30 a5
  have g1:(family T 1).card≤T.val.card*1:=total T 1 (by decide)
  have g2:(family T 2).card≤T.val.card*2:=total T 2 (by decide)
  have g3:(family T 3).card≤T.val.card*6:=total T 3 (by decide)
  have z:(∑S∈family T 0,contribution T 5 S)=0:=by
    apply sum_eq_zero;intro S hs
    obtain ⟨mk,con⟩:=mem_filter.mp hs
    have sz:=(mem_powersetCard.mp mk).2
    exact (Nat.lt_irrefl 0 (sz ▸ card_pos.mpr con.1)).elim
  rw [rank_totals hn T 5]
  norm_num only [sum_range_succ,sum_range_zero,z,zero_add]
  omega

end
end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.upper13583
