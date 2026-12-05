import SmallFaceTable
import ResidualConvolution
import TwoDeleted

open OMA.S_mo_511219 AssocCuts AssocMarked
namespace PolygonShell

private theorem single_distance {n : ℕ} (T : Tri n) (d size : ℕ)
    (profile : Set.ncard {V : Tri n | Disjoint T.val V.val}=size)
    (hit : ∀ V : Tri n,Disjoint T.val V.val →
      (assoc n).Reachable T V ∧ (assoc n).dist T V=d) (k : ℕ) :
    residual T T.val k=if k=d then size else 0 := by
  by_cases same : k=d
  · subst k
    rw [if_pos rfl,←profile]
    apply congrArg Set.ncard
    ext V
    change (((assoc n).Reachable T V ∧ (assoc n).dist T V=d) ∧ T.val\V.val=T.val) ↔ _
    rw [Finset.sdiff_eq_self_iff_disjoint]
    exact ⟨And.right,fun h=>⟨hit V h,h⟩⟩
  · rw [if_neg same,AssocCuts.residual]
    suffices {V : Tri n | residualProp T T.val k V}=∅ by rw [this,Set.ncard_empty]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro V hv
    exact same (hv.1.2.symm.trans (hit V (Finset.sdiff_eq_self_iff_disjoint.mp hv.2)).2)

theorem quadrilateral (T : Tri 4) (k : ℕ) : residual T T.val k=if k=1 then 1 else 0 := by
  apply single_distance T 1 1 (SmallFaceTable.quadrilateral T) _ k
  intro V dis
  have one : (T.val\V.val).card=1 := by rw [Finset.sdiff_eq_self_of_disjoint dis,AssocEnum.size_tri (by decide)]
  have adj : (assoc 4).Adj T V := (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨by rintro rfl;simp at one,Or.inl one⟩
  exact ⟨adj.reachable,(SimpleGraph.dist_eq_one_iff_adj).mpr adj⟩

theorem pentagon (T : Tri 5) (k : ℕ) : residual T T.val k=if k=2 then 2 else 0 := by
  apply single_distance T 2 2 (SmallFaceTable.pentagon T) _ k
  intro V dis
  have two : (T.val\V.val).card=2 := by rw [Finset.sdiff_eq_self_of_disjoint dis,AssocEnum.size_tri (by decide)]
  obtain ⟨W,hw,hv⟩:=two_deleted_path (by decide) two
  let w : (assoc 5).Walk T V:=.cons hw (.cons hv .nil)
  have reach : (assoc 5).Reachable T V:=⟨w⟩
  have le : (assoc 5).dist T V≤2:=(assoc 5).dist_le w
  have ge:=deleted_le_dist (by decide) reach
  exact ⟨reach,by omega⟩

#print axioms quadrilateral
#print axioms pentagon
end PolygonShell
