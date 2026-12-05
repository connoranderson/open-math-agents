import SubcubicCounts

/-! The number of three-edge paths in a subcubic tree, counted at their middle edge. -/
open Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def dartSum (f : V → V → ℤ) : ℤ := ∑ u, ∑ v ∈ G.neighborFinset u, f u v
noncomputable def centered (v : V) : ℤ := G.degree v - 2
noncomputable def branch (v : V) : ℤ := if G.degree v=3 then 1 else 0

private theorem dart_add (f g : V → V → ℤ) :
    dartSum G (fun u v => f u v + g u v) = dartSum G f + dartSum G g := by
  simp [dartSum,sum_add_distrib]

private theorem dart_swap (f : V → V → ℤ) :
    dartSum G (fun u v => f v u)=dartSum G f := by
  classical
  unfold dartSum
  simp_rw [neighborFinset_eq_filter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [G.adj_comm v u]

private theorem dart_fst (f : V → ℤ) :
    dartSum G (fun u _ => f u)=∑ u,(G.degree u : ℤ)*f u := by
  simp [dartSum,card_neighborFinset_eq_degree]

private theorem degree_total : (∑ u, (G.degree u:ℤ)) = 2 * (G.edgeFinset.card:ℤ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem branches : ∑ u, branch G u = (branchCount G:ℤ) := by
  simp [branch,branchCount]

private theorem branch_darts (acyclic : G.IsAcyclic) :
    dartSum G (fun u v=> branch G u*branch G v)≤2*(branchCount G:ℤ) := by
  classical
  let B : Finset V := univ.filter (fun u => G.degree u=3)
  let S : Set V := {u | G.degree u=3}
  let H := G.induce S
  have hH : H.IsAcyclic := acyclic.induce S
  have bd := forest_bound H hH
  have memB (u : V) : u∈B ↔ G.degree u=3 := by simp [B]
  have side (u : S) : (H.degree u:ℤ) = ∑ v∈G.neighborFinset u, branch G v := by
    have fin := congrArg Finset.card (G.map_neighborFinset_induce (s:=S) u)
    rw [card_map,card_neighborFinset_eq_degree] at fin
    have dd : H.degree u = ((G.neighborFinset (u:V)).filter (fun v=>G.degree v=3)).card := by
      refine fin.trans ?_
      congr 1
      ext v
      simp [S]
    rw [dd]
    simp [branch]
  have elim : dartSum G (fun u v=> branch G u*branch G v)=∑ u : S, (H.degree u:ℤ) := by
    unfold dartSum
    simp_rw [← mul_sum]
    rw [show (∑ u : S, (H.degree u:ℤ)) = ∑ u : {x // G.degree x=3}, ∑ v∈G.neighborFinset (u:V), branch G v
         from sum_congr rfl (fun u _=>side u)]
    rw [← B.sum_subtype (p:=fun u=>G.degree u=3) (fun v=>memB v) (f:=fun x=>∑ v∈G.neighborFinset x,branch G v)]
    dsimp only [B]
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : G.degree u=3 <;> simp [branch,h]
  have size : Fintype.card S=branchCount G := by
    exact Fintype.card_subtype _
  rw [elim,degree_total]
  exact_mod_cast (show 2*H.edgeFinset.card≤2*branchCount G by omega)

noncomputable def twicePaths (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  dartSum G (fun u v=>((G.degree u:ℤ)-1)*((G.degree v:ℤ)-1))

theorem three_edge_paths [Nontrivial V] (tree : G.IsTree) (big : 2≤G.edgeFinset.card)
    (cap : ∀v, G.degree v≤3) :
    twicePaths G ≤ 2*((G.edgeFinset.card:ℤ)-2+3*branchCount G) := by
  classical
  have lo (v : V) : 1≤G.degree v := G.degree_pos_iff_exists_adj v |>.mpr
    (tree.connected.preconnected.exists_adj_of_nontrivial v)
  have per (v : V) : (G.degree v:ℤ)*centered G v=2*branch G v+((G.degree v:ℤ)-2) := by
    have hi:=cap v
    have le:=lo v
    unfold centered branch
    interval_cases h : G.degree v <;> decide
  have deg := degree_total G
  have n : (G.edgeFinset.card:ℤ)+1=Fintype.card V := by exact_mod_cast tree.card_edgeFinset
  have formula : ∑ u, (G.degree u:ℤ)*centered G u=2*(branchCount G:ℤ)-2 := by
    simp_rw [per]
    rw [sum_add_distrib,←mul_sum,branches,sum_sub_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul] at *
    linarith
  have quo : dartSum G (fun u v=>centered G u*centered G v) ≤ dartSum G (fun u v=>branch G u*branch G v) := by
    unfold dartSum
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v hv
    have hUV: G.Adj u v:= (G.mem_neighborFinset ..).mp hv
    have excl := no_leaf_pair G tree big hUV
    have arith (a b : ℕ) (ap : 1≤a) (bp : 1≤b) (ac : a≤3) (bc : b≤3)
        (no : a=1 → b≠1) : ((a:ℤ)-2)*((b:ℤ)-2) ≤
          (if a=3 then (1:ℤ) else 0)*(if b=3 then 1 else 0) := by
      interval_cases a <;> interval_cases b <;> norm_num at *
    exact arith _ _ (lo u) (lo v) (cap u) (cap v) excl
  have expand : twicePaths G = dartSum G (fun _ _=>1) +
      dartSum G (fun u _=>centered G u) + dartSum G (fun _ v=>centered G v) +
      dartSum G (fun u v=>centered G u*centered G v) := by
    rw [←dart_add,←dart_add,←dart_add]
    unfold twicePaths
    congr 1
    funext u v
    unfold centered
    ring
  have swap := dart_swap G (fun u _=>centered G u)
  rw [expand,swap,dart_fst,dart_fst,formula] 
  simp only [mul_one] 
  linarith [branch_darts G tree.isAcyclic]

end AssocThird.Tree
#print axioms AssocThird.Tree.three_edge_paths
