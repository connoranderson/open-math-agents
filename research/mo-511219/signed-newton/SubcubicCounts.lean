import Mathlib

/-! Degree counts used for the first four shells of a subcubic dual tree. -/
open Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def branchCount : ℕ := (univ.filter fun v => G.degree v = 3).card

noncomputable def adjacentPairs : ℕ := ∑ v, (G.degree v).choose 2

omit [DecidableEq V] in
theorem degree_counts [Nontrivial V] (tree : G.IsTree) (cap : ∀v,G.degree v ≤ 3) :
    adjacentPairs G + 1 = G.edgeFinset.card + branchCount G ∧
    2*branchCount G + 1 ≤ G.edgeFinset.card := by
  classical
  let flag (v : V) : ℕ := if G.degree v=3 then 1 else 0
  have flags : ∑ v, flag v = branchCount G := by simp [flag,branchCount]
  have lo (v : V) : 1≤G.degree v := G.degree_pos_iff_exists_adj v |>.mpr
    (tree.connected.preconnected.exists_adj_of_nontrivial v)
  have atVertex (v : V) : (G.degree v).choose 2+1=G.degree v+flag v := by
    have h:=cap v
    have l:=lo v
    dsimp [flag]
    interval_cases h' : G.degree v <;> decide
  have atBranch (v : V) : 2*flag v+1≤G.degree v := by
    have h:=cap v
    have l:=lo v
    dsimp [flag]
    interval_cases h' : G.degree v <;> decide
  have eq := sum_congr (s₁:=univ) rfl (fun v _ => atVertex v)
  have ineq := sum_le_sum (s:=univ) (fun v _ => atBranch v)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    ← mul_sum,flags,G.sum_degrees_eq_twice_card_edges] at eq ineq
  have n:=tree.card_edgeFinset
  unfold adjacentPairs
  omega

omit [DecidableEq V] in
theorem forest_bound (H : SimpleGraph V) [DecidableRel H.Adj] (h : H.IsAcyclic) :
    H.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl empty =>
    let := empty
    simp [SimpleGraph.edgeFinset]
  | inr nonempty =>
    let := nonempty
    obtain ⟨T,le,_,ht⟩ := (SimpleGraph.connected_top (V:=V)).exists_isTree_le_of_le_of_isAcyclic
      (show H≤⊤ from le_top) h
    let : DecidableRel T.Adj := Classical.decRel _
    exact (card_le_card (edgeFinset_mono le)).trans (by have := ht.card_edgeFinset;omega)

theorem no_leaf_pair [Nontrivial V] (tree : G.IsTree) (big : 2≤G.edgeFinset.card)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=1) : G.degree v≠1 := by
  classical
  intro dv
  obtain ⟨u',hu,onlyU⟩:=degree_eq_one_iff_existsUnique_adj.mp du
  obtain ⟨v',hv,onlyV⟩:=degree_eq_one_iff_existsUnique_adj.mp dv
  have cover (x : V) : x=u ∨ x=v := by
    have hx := (G.reachable_iff_reflTransGen u x).mp (tree.connected u x)
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ adj ih =>
      rcases ih with rfl|rfl
      · exact Or.inr ((onlyU _ adj).trans (onlyU _ uv).symm)
      · exact Or.inl ((onlyV _ adj).trans (onlyV _ uv.symm).symm)
  have all : (univ : Finset V)⊆{u,v} := by
    intro x _
    simpa only [mem_insert,mem_singleton] using cover x
  have count:=card_le_card all
  have p:=tree.card_edgeFinset
  rw [card_univ] at count
  have small : ({u,v} : Finset V).card≤2 := by simpa only [card_singleton] using (card_insert_le u ({v} : Finset V))
  omega

end AssocThird.Tree
#print axioms AssocThird.Tree.degree_counts
#print axioms AssocThird.Tree.forest_bound
