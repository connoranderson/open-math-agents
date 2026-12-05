import FourthDualClass
import JointQuartets
open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts

theorem AssocCuts.FaceModel.map_linked {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n}
    (model : FaceModel T U f) {S : Finset (Diag m)} (sub : S⊆U.val)
    (h : linked U S) : linked T (S.map f) := by
  refine ⟨h.1.map,?_⟩
  intro L R cover dis ln rn
  have ls : L⊆S.map f := cover ▸ subset_union_left
  have rs : R⊆S.map f := cover ▸ subset_union_right
  obtain ⟨A,a,rfl⟩ := subset_map_iff.mp ls
  obtain ⟨B,b,rfl⟩ := subset_map_iff.mp rs
  rw [←map_union,map_inj] at cover
  obtain ⟨x,hx,y,hy,c⟩ := h.2 A B cover ((disjoint_map _).mp dis) (map_nonempty.mp ln) (map_nonempty.mp rn)
  exact ⟨_,mem_map_of_mem _ hx,_,mem_map_of_mem _ hy,(model.conflicts x (sub (a hx)) y (sub (b hy))).mpr c⟩

namespace PolygonShell.Fifth

theorem quartet_lower {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=4) :
    (if linked T S ∧ h T S=4 then (-1:ℤ) else 0) ≤ quarticCorrection T S := by
  classical
  rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,labels,model⟩|sp
  · obtain rfl : m=7 := by omega
    have linkedS : linked T S := labels ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by decide) U)
    have eh : h T S=h U U.val := labels ▸ model.h_eq (Subset.rfl)
    have ez : quarticCorrection T S=quarticCorrection U U.val := by
      rw [←labels,quarticCorrection,model.residual_eq (Subset.rfl),model.h_eq (Subset.rfl),
        model.matching_eq (Subset.rfl),model.totalCorrection_eq (Subset.rfl)]
      rfl
    rw [eh,ez]
    rcases Heptagon.corrections U with e|e|e|e
    all_goals simp only [Prod.mk.injEq] at e
    all_goals simp [linkedS,e.1,e.2.2.2]
  · rw [correction_disconnected_split hn T S sub sz sp]
    split <;> decide

theorem totalZ_lower {n : ℕ} (hn : 3≤n) (T : Tri n) : -(connectedClass T 4 4:ℤ) ≤ totalZ T := by
  classical
  let fork (S : Finset (Diag n)) := linked T S ∧ h T S=4
  calc
    -(connectedClass T 4 4:ℤ) = ∑S∈T.val.powersetCard 4,if fork S then (-1:ℤ) else 0 := by
      rw [←sum_filter]
      simp [fork,connectedClass]
    _ ≤ _ := by
      apply sum_le_sum
      intro S hs
      exact quartet_lower hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.totalZ_lower
