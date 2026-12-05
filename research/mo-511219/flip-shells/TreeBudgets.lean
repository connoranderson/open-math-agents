import TreeLayers

/-! Upper bounds for the first four distance layers in the dual tree, counted
as ordered vertex pairs. -/
open Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def orderedLayer (k : ℕ) : Finset (V×V) :=
  univ.filter (fun p => G.dist p.1 p.2=k)

omit [DecidableRel G.Adj] in
theorem orderedLayer_card (k : ℕ) : (orderedLayer G k).card=totalLayer G k := by
  classical
  unfold orderedLayer totalLayer layer
  simp only [card_filter,Fintype.sum_prod_type]

private theorem layer_one (u : V) : layer G u 1=G.neighborFinset u := by
  ext v
  simp only [mem_layer,mem_neighborFinset,dist_eq_one_iff_adj]

theorem count_one : totalLayer G 1 = 2*G.edgeFinset.card := by
  unfold totalLayer
  simp only [layer_one,card_neighborFinset_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

omit [DecidableRel G.Adj] in
private theorem count_weight (k : ℕ) (f : V→ℕ) :
    (∑ u,∑ v∈layer G u k,f v) = ∑ v,(layer G v k).card*f v := by
  classical
  unfold layer
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← Nat.nsmul_eq_mul,←sum_const]
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  rw [G.dist_comm (u:=u) (v:=v)]

theorem count_two (tree : G.IsTree) (cap : ∀v,G.degree v≤3) :
    totalLayer G 2=2*adjacentPairs G := by
  unfold totalLayer adjacentPairs
  simp_rw [layer_step G tree _ (by decide : 1≤1)]
  rw [count_weight]
  simp only [layer_one,card_neighborFinset_eq_degree]
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  have h:=cap v
  interval_cases z:G.degree v <;> decide

theorem count_three [Nontrivial V] (tree : G.IsTree) :
    (totalLayer G 3:ℤ)=twicePaths G := by
  classical
  unfold totalLayer
  simp_rw [layer_step G tree _ (by decide : 1≤2)]
  rw [count_weight]
  simp_rw [layer_step G tree _ (by decide : 1≤1),layer_one,sum_mul]
  unfold twicePaths dartSum
  push_cast
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have lo (w : V) : 1≤G.degree w := G.degree_pos_iff_exists_adj w |>.mpr
    (tree.connected.preconnected.exists_adj_of_nontrivial w)
  rw [Nat.cast_sub (lo v),Nat.cast_sub (lo u)]
  simp only [Nat.cast_one]
  ring

theorem layer_growth (tree : G.IsTree) (K : ℕ) (cap : ∀v,G.degree v≤K+1) {k : ℕ} (hk : 1≤k) :
    totalLayer G (k+1) ≤ K * totalLayer G k := by
  unfold totalLayer
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [layer_step G tree u hk]
  calc
    (∑ v∈layer G u k,(G.degree v-1)) ≤ ∑ _v∈layer G u k,K := sum_le_sum fun v _ => by have :=cap v;omega
    _ = _ := by simp [mul_comm]

theorem cap_two_of_no_branch (cap : ∀v,G.degree v≤3) (none : branchCount G=0) :
    ∀v,G.degree v≤2 := by
  classical
  intro v
  have h:=cap v
  by_contra! higher
  have dv : G.degree v=3 := by omega
  have mem : v∈univ.filter (fun u=>G.degree u=3) := by simp [dv]
  have positive:=card_pos.mpr ⟨v,mem⟩
  unfold branchCount at none
  omega

omit [DecidableRel G.Adj] in
private theorem four_at_vertex (u : V) :
    1+(layer G u 1).card+(layer G u 2).card+(layer G u 3).card+(layer G u 4).card ≤ Fintype.card V := by
  classical
  let singleton : V→ℕ := fun v => if v=u then 1 else 0
  have single : ∑ v,singleton v=1 := by simp [singleton]
  conv_lhs => lhs; lhs; lhs; lhs; rw [←single]
  rw [show Fintype.card V=(∑ _v : V,(1:ℕ)) by simp]
  simp only [layer,card_filter]
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases eq : v=u
  · subst v; simp [singleton]
  · simp only [singleton,if_neg eq]
    by_cases h1 : G.dist u v=1 <;> by_cases h2 : G.dist u v=2 <;>
      by_cases h3 : G.dist u v=3 <;> by_cases h4 : G.dist u v=4 <;> simp_all

theorem endpoint_bound (tree : G.IsTree) :
    totalLayer G 2 + totalLayer G 3 + totalLayer G 4 ≤ 2*G.edgeFinset.card.choose 2 := by
  have total := sum_le_sum (s:=(univ : Finset V)) (fun u _=>four_at_vertex G u)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at total
  have n := tree.card_edgeFinset
  let d:=G.edgeFinset.card
  change Fintype.card V + totalLayer G 1 + totalLayer G 2+totalLayer G 3+totalLayer G 4 ≤ _ at total
  rw [count_one] at total
  have choose : 2*d.choose 2 = d*(d-1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose d 2
    simpa [Nat.descFactorial_succ,Nat.factorial_succ,mul_comm] using h.symm
  change _ ≤ 2*d.choose 2
  rw [choose]
  change d+1=Fintype.card V at n
  rw [←n] at total
  have nat_bound (q z : ℕ) (h : q+1+2*q+z≤(q+1)*(q+1)) : z≤q*(q-1) := by
    cases q with
    | zero => simp at h ⊢;omega
    | succ q => rw [Nat.succ_sub_one]; nlinarith
  apply nat_bound
  simpa only [d,add_assoc] using total


end AssocThird.Tree
#print axioms AssocThird.Tree.count_three
#print axioms AssocThird.Tree.endpoint_bound
