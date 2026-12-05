import ShellFibers
import RankFourProfile
import LocalShellCorrections
import RankThreeIncidence

open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts AssocMarked AssocFar
namespace PolygonShell
private instance (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance

theorem residual_le_rank {n : ℕ} (hn : 2≤n) (T : Tri n) (S : Finset (Diag n)) (k : ℕ)
    (lt : k<S.card) : residual T S k=0 := by
  have eq : {V : Tri n | residualProp T S k V}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro V hv
    have bound:=deleted_le_dist hn hv.1.1
    rw [hv.2,hv.1.2] at bound
    omega
  simp [AssocCuts.residual,eq]

theorem shell_by_rank {n : ℕ} (hn : 2≤n) (T : Tri n) (k : ℕ) :
    s n T k=∑ r∈range (k+1),∑ S∈T.val.powersetCard r,residual T S k := by
  classical
  let := Fintype.ofFinite (Tri n)
  let Y:=(univ : Finset (Tri n)).filter (fun V=>(assoc n).Reachable T V ∧ (assoc n).dist T V=k)
  let F:=(range (k+1)).biUnion (fun r=>T.val.powersetCard r)
  have setY : {V : Tri n | (assoc n).Reachable T V ∧ (assoc n).dist T V=k}=(Y:Set (Tri n)) := by
    ext;simp [Y]
  have fits (V) (hv : V∈Y) : T.val\V.val∈F := by
    obtain ⟨reach,dist⟩:=(mem_filter.mp hv).2
    have bound:=deleted_le_dist hn reach
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨sdiff_subset,rfl⟩⟩
  have dis : (range (k+1):Set ℕ).PairwiseDisjoint (fun r=>T.val.powersetCard r) := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun _ hi hj=>ne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2))
  rw [s,setY,Set.ncard_coe_finset,card_eq_sum_card_fiberwise (f:=fun V : Tri n=>T.val\V.val) fits,
    ←sum_biUnion dis]
  apply sum_congr rfl
  intro S _
  have eq : {V : Tri n | residualProp T S k V}= ((Y.filter (fun V=>T.val\V.val=S)):Set (Tri n)) := by
    ext;simp [Y,residualProp]
  rw [AssocCuts.residual,eq,Set.ncard_coe_finset]

theorem shell_four {n : ℕ} (hn : 3≤n) (T : Tri n) :
    s n T 4=(∑ S∈T.val.powersetCard 3,residual T S 4)+(∑S∈T.val.powersetCard 4,residual T S 4) := by
  classical
  have vanish (r : ℕ) (hr : r≤2) : ∑S∈T.val.powersetCard r,residual T S 4=0 := by
    apply sum_eq_zero
    intro S hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    obtain ⟨v,_,eq⟩:=RankFour.tables hn T S sub (by omega)
    rw [eq,if_neg (by omega),if_neg (by omega),add_zero]
  rw [shell_by_rank (by omega) T 4]
  simp only [sum_range_succ,sum_range_zero,vanish 0 (by decide),vanish 1 (by decide),vanish 2 (by decide),zero_add]

theorem sum_subset_weights {α M : Type*} [DecidableEq α] [AddCommMonoid M] (X : Finset α)
    (r t : ℕ) (small : t≤r) (w : Finset α → M) :
    (∑S∈X.powersetCard r,∑A∈S.powersetCard t,w A) =
    (X.card-t).choose (r-t) • ∑A∈X.powersetCard t,w A := by
  classical
  have eq (S : Finset α) (hs : S∈X.powersetCard r) :
        S.powersetCard t=(X.powersetCard t).filter (·⊆S) := by
    ext A
    simp only [mem_powersetCard,mem_filter]
    exact ⟨fun h=>⟨⟨h.1.trans (mem_powersetCard.mp hs).1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑S∈X.powersetCard r,∑A∈X.powersetCard t,if A⊆S then w A else 0 := by
      apply sum_congr rfl;intro S hs;rw [eq S hs,sum_filter]
    _ = ∑A∈X.powersetCard t,∑S∈(X.powersetCard r).filter (A⊆·),w A := by
      rw [sum_comm];simp only [sum_filter]
    _ = _ := by
      rw [Finset.smul_sum]
      apply sum_congr rfl;intro A ha
      obtain ⟨sub,sz⟩:=mem_powersetCard.mp ha
      rw [sum_const,card_filter_powersetCard_subset A X r sub (by omega),sz]


end PolygonShell
#print axioms PolygonShell.shell_by_rank
#print axioms PolygonShell.shell_four
