import AllFlips
open Classical Finset OMA.S_mo_511219
namespace AssocMarked

private instance (n : ℕ) : Finite (Tri n) := by unfold Tri; infer_instance

/-- Two successive edges can reach at most D(D-1) distinct points at distance two. -/
theorem regular_second_shell {α : Type*} [Finite α] (G : SimpleGraph α) (D : ℕ)
    (reg : ∀v, (Set.ncard {u | G.Adj v u})=D) (v : α) :
    Set.ncard {w | G.Reachable v w ∧ G.dist v w=2} ≤ D*(D-1) := by
  classical
  let := Fintype.ofFinite α
  let neighbors (w : α) := (univ : Finset α).filter (G.Adj w)
  have card (w : α) : (neighbors w).card = D := by
    have h : {u | G.Adj w u} = ((neighbors w : Finset α) : Set α) := by ext; simp [neighbors]
    simpa only [h,Set.ncard_coe_finset] using reg w
  let shell := univ.filter (fun w=>G.Reachable v w ∧ G.dist v w=2)
  have bind : shell ⊆ (neighbors v).biUnion (fun w=>(neighbors w).erase v) := by
    intro x hx
    obtain ⟨reach,hx2⟩:=(mem_filter.mp hx).2
    have ed : G.edist v x=2 := by rw [←reach.coe_dist_eq_edist,hx2]; rfl
    obtain ⟨vx,_,w,hw⟩:=SimpleGraph.edist_eq_two_iff.mp ed
    obtain ⟨vw,xw⟩:=G.mem_commonNeighbors.mp hw
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,vw⟩,
      mem_erase.mpr ⟨vx.symm,mem_filter.mpr ⟨mem_univ _,xw.symm⟩⟩⟩
  have heq : {w | G.Reachable v w ∧ G.dist v w=2} = (shell : Set α) := by ext; simp [shell]
  rw [heq,Set.ncard_coe_finset]
  calc
    shell.card ≤ ((neighbors v).biUnion (fun w=>(neighbors w).erase v)).card := card_le_card bind
    _ ≤ ∑w∈neighbors v,((neighbors w).erase v).card := card_biUnion_le
    _ = ∑_w∈neighbors v,(D-1) := by
      apply sum_congr rfl
      intro w hw
      have wv:= (mem_filter.mp hw).2.symm
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,wv⟩),card]
    _ = D*(D-1) := by simp [card v]

theorem first_shell_counts {n : ℕ} (hn : 2≤n) (U : Tri n) :
    s n U 0=1 ∧ s n U 1=n-3 ∧ s n U 2≤(n-3)*(n-4) := by
  have zero : {V : Tri n | (assoc n).Reachable U V ∧ (assoc n).dist U V=0}= {U} := by
    ext V
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨reach,h⟩
      exact (reach.dist_eq_zero_iff.mp h).symm
    · rintro rfl;exact ⟨SimpleGraph.Reachable.refl _,SimpleGraph.dist_self⟩
  have one : {V : Tri n | (assoc n).Reachable U V ∧ (assoc n).dist U V=1}=
      {V : Tri n | (assoc n).Adj U V} := by
    ext V
    simp only [Set.mem_ofPred_eq,SimpleGraph.dist_eq_one_iff_adj]
    exact ⟨And.right,fun a=>⟨a.reachable,a⟩⟩
  refine ⟨by simp only [s,zero,Set.ncard_singleton],by simpa only [s,one] using neighbors_count hn U,?_⟩
  exact regular_second_shell (assoc n) (n-3) (neighbors_count hn) U

theorem all_roots_first_log_concavity {n : ℕ} (hn : 2≤n) (U : Tri n) :
    s n U 0*s n U 2 ≤ (s n U 1)^2 := by
  obtain ⟨zero,one,two⟩:=first_shell_counts hn U
  rw [zero,one,one_mul,pow_two]
  exact two.trans (Nat.mul_le_mul_left _ (by omega))

#print axioms regular_second_shell
#print axioms first_shell_counts
#print axioms all_roots_first_log_concavity
end AssocMarked
