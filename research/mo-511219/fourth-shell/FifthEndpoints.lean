import FourthFivePaths
open Classical Finset SimpleGraph OMA.S_mo_511219 AssocFar AssocThird.Tree
namespace PolygonShell.Fifth

private theorem distance_budget {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tree : G.IsTree) : totalLayer G 2+totalLayer G 3+totalLayer G 4+totalLayer G 5≤2*G.edgeFinset.card.choose 2 := by
  classical
  have budget : (∑k∈range 6,totalLayer G k)≤Fintype.card V*Fintype.card V := by
    simp_rw [←orderedLayer_card]
    change (∑k∈range 6,((univ:Finset (V×V)).filter (fun p=>G.dist p.1 p.2=k)).card)≤_
    rw [sum_card_fiberwise_eq_card_filter univ (range 6) (fun p : V×V=>G.dist p.1 p.2)]
    simpa using card_le_card (filter_subset (fun p:V×V=>G.dist p.1 p.2∈range 6) univ)
  have z : totalLayer G 0=Fintype.card V := by
    unfold totalLayer
    have one (u : V) : (layer G u 0).card=1 := by
      have eq : layer G u 0={u} := by ext v; simp [layer,tree.connected.dist_eq_zero_iff,eq_comm]
      rw [eq,card_singleton]
    simp [one]
  simp only [sum_range_succ,sum_range_zero,zero_add,z,count_one] at budget
  let d:=G.edgeFinset.card
  have size : d+1=Fintype.card V := tree.card_edgeFinset
  rw [←size] at budget
  have choose : 2*d.choose 2=d*(d-1) := by
    simpa [Nat.descFactorial_succ,Nat.factorial_succ,mul_comm] using (Nat.descFactorial_eq_factorial_mul_choose d 2).symm
  change _≤2*d.choose 2
  rw [choose]
  have numeric (q s : ℕ) (h : q+1+2*q+s≤(q+1)*(q+1)) : s≤q*(q-1) := by
    cases q with
    | zero => simp at h ⊢;omega
    | succ q => rw [Nat.succ_sub_one];nlinarith
  apply numeric
  simpa only [d,add_assoc] using budget

set_option maxHeartbeats 1500000 in
theorem fifth_endpoint_budget {n : ℕ} (hn : 3≤n) (T : Tri n) :
    connectedClass T 5 4+fourPaths T+tripleClass T 2+(conflictPairs T).card≤T.val.card.choose 2 := by
  classical
  let G:=AssocDual.graph T
  let F : Finset (Finset G.edgeSet):=univ.filter (fun S=>realizes G S 5)
  have spec (S) : S∈F ↔ realizes G S 5 := by simp [F]
  have sub : AssocDual.treeClass G 5 4⊆F := by
    intro S hs
    obtain ⟨mem,linked,ct⟩:=mem_filter.mp hs
    have sz:=(mem_powersetCard.mp mem).2
    have center:=AssocDual.contacts_centers hn T S linked
    change (AssocDual.meetingPairs G S).card=4 at ct
    rw [ct,sz] at center
    change 4=5-1+(AssocDual.centers G S).card at center
    have degree:=AssocDual.local_degree_two G (AssocDual.subcubic T) (show (AssocDual.centers G S).card=0 by omega)
    obtain ⟨u,v,w,hp,eq⟩:=AssocDual.pathSupport_of_linked G (AssocDual.isTree hn T) linked degree
    exact (spec _).mpr ⟨u,v,w,hp,(support_card G hp).symm.trans (eq ▸ sz),eq⟩
  have p5:=ordered_supports G (AssocDual.isTree hn T) 5 (by decide) F spec
  have p4 : totalLayer G 4=2*fourPaths T := by rw [AssocDual.fourPaths_eq];exact four_path_count G (AssocDual.isTree hn T)
  have p3 : totalLayer G 3=2*tripleClass T 2 := by rw [AssocDual.tripleClass_eq];exact three_path_count G (AssocDual.isTree hn T)
  have p2 : totalLayer G 2=2*(conflictPairs T).card := by rw [AssocDual.native_adjacent];exact count_two G (AssocDual.isTree hn T) (AssocDual.subcubic T)
  have p:=distance_budget G (AssocDual.isTree hn T)
  have e : G.edgeFinset.card=T.val.card:=G.edgeFinset_card.trans (AssocDual.edge_count T)
  rw [p2,p3,p4,p5,e] at p
  rw [AssocDual.class_eq]
  have l:=card_le_card sub
  change (AssocDual.treeClass G 5 4).card+fourPaths T+tripleClass T 2+(conflictPairs T).card≤T.val.card.choose 2
  omega
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fifth_endpoint_budget
