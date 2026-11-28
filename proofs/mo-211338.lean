import OMAStatements.S_mo_211338

namespace OMA.S_mo_211338
open Polynomial
open scoped Polynomial

private lemma node_degree {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (x : Fin n → R) (A : Finset (Fin n)) :
    (node x A).natDegree=A.card := by
  rw [node,natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C (x i))]
  simp

private lemma cross_identity {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (x : Fin n → R)
    (A B : Finset (Fin n)) : (crossMatrix x A B).det = ∏ i ∈ A, ∏ j ∈ B, (x j-x i) := by
  change resultant (node x B) (node x A) B.card A.card = _
  rw [← node_degree x B, node, resultant_prod_left B (fun i => X-C (x i)) (node x A) A.card
    (by simp) (node_degree x A).le]
  simp only [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ (node_degree x A).le]
  simp only [node,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_comm

end OMA.S_mo_211338

open OMA.S_mo_211338 in
theorem OMA.solution : type_of% @OMA.S_mo_211338.main := by
  intro R _ _ n x A B _ _ _
  rw [cross_identity]
  refine ⟨rfl,?_⟩
  simp only [Finset.prod_ne_zero_iff,sub_ne_zero]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j => forall_congr' fun _ => ne_comm
