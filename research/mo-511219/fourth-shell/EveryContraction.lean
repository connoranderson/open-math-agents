import OrdinalFactor
import ContractionComposition

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace AssocContraction

theorem surjective_project_valid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : Fin n →o Fin m)
    (surj : Function.Surjective f) (U : Tri n) :
    IsTriangulation m (projectFinset f U.val) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  apply surjection_induction m (fun j g => ∀T:Tri (j+1),IsTriangulation (m+1) (projectFinset g T.val)) _ _ n f surj U
  · intro T
    rw [projectFinset_id T.val T.prop.1]
    exact T.prop
  · intro j i g onto ih T
    rw [←projectFinset_comp _ _ onto]
    exact ih ⟨_,project_valid i T⟩

end AssocContraction
#print axioms AssocContraction.surjective_project_valid
