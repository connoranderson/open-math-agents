import FifthEndpoints
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocFar AssocThird.Tree
namespace PolygonShell.Fifth

private theorem odd_budget {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tree : G.IsTree) : 2*(totalLayer G 1+totalLayer G 3+totalLayer G 5) ≤ (Fintype.card V)^2 := by
  classical
  let c : G.Coloring Bool:=recolorOfEquiv G finTwoEquiv tree.coloringTwo
  let A : Finset V:=univ.filter (fun v=>c v=true)
  let B : Finset V:=univ.filter (fun v=>c v=false)
  have size : A.card+B.card=Fintype.card V:=by
    have z:=card_filter_add_card_filter_not (s:=(univ:Finset V)) (p:=fun v=>c v=true)
    simpa only [A,B,Bool.not_eq_true,card_univ] using z
  let I : Finset ℕ:={1,3,5}
  let E:=(univ:Finset (V×V)).filter (fun q=>G.dist q.1 q.2∈I)
  have total : totalLayer G 1+totalLayer G 3+totalLayer G 5=E.card := by
    have z:=sum_card_fiberwise_eq_card_filter (univ:Finset (V×V)) I (fun p=>G.dist p.1 p.2)
    change (∑k∈I,(orderedLayer G k).card)=E.card at z
    simpa [I,orderedLayer_card,add_assoc] using z
  have across : E⊆(A×ˢB)∪(B×ˢA) := by
    rintro ⟨u,v⟩ uv
    obtain ⟨p,_,len⟩:=tree.connected.exists_path_of_dist u v
    have odd : Odd p.length := by
      rw [len]
      have z:=(mem_filter.mp uv).2
      change G.dist u v∈({1,3,5}:Finset ℕ) at z
      simp only [mem_insert,mem_singleton] at z
      rcases z with z|z|z <;> rw [z] <;> decide
    have op:=(c.odd_length_iff_not_congr p).mp odd
    cases cu : c u <;> cases cv : c v <;> simp_all [A,B]
  have bd : E.card≤A.card*B.card+B.card*A.card := by
    simpa only [card_product] using (card_le_card across).trans (card_union_le ..)
  rw [total,←size]
  have sq : 0≤((A.card:ℤ)-B.card)^2:=sq_nonneg _
  zify at bd ⊢
  nlinarith

set_option maxHeartbeats 1500000 in
theorem five_layer_le {n : ℕ} (hn : 3≤n) (T : Tri n) :
    2*connectedClass T 5 4≤totalLayer (AssocDual.graph T) 5 := by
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
  rw [AssocDual.class_eq,p5]
  exact Nat.mul_le_mul_left 2 (card_le_card sub)

theorem fifth_odd_budget {n : ℕ} (hn : 3≤n) (T : Tri n) :
    4*(T.val.card+tripleClass T 2+connectedClass T 5 4)≤(T.val.card+1)^2 := by
  classical
  let G:=AssocDual.graph T
  have tree:=AssocDual.isTree hn T
  have even:=odd_budget G tree
  have p3 : totalLayer G 3=2*tripleClass T 2:=by rw [AssocDual.tripleClass_eq];exact three_path_count G tree
  have e : G.edgeFinset.card=T.val.card:=G.edgeFinset_card.trans (AssocDual.edge_count T)
  have sz : T.val.card+1=Fintype.card (AssocDual.Face T):=e ▸ tree.card_edgeFinset
  rw [count_one,p3,e,←sz] at even
  have p5:=five_layer_le hn T
  change 2*connectedClass T 5 4≤totalLayer G 5 at p5
  omega

theorem fifth_chain {n : ℕ} (hn : 3≤n) (T : Tri n) (no : tripleClass T 3=0) :
    connectedClass T 5 4≤fourPaths T := by
  classical
  let G:=AssocDual.graph T
  have tree:=AssocDual.isTree hn T
  have cap:=cap_two_of_no_branch G (AssocDual.subcubic T) (by rw [←AssocDual.native_stars hn T];exact no)
  have g:=layer_growth G tree 1 cap (k:=4) (by decide)
  have p4 : totalLayer G 4=2*fourPaths T:=by rw [AssocDual.fourPaths_eq];exact four_path_count G tree
  have p5:=five_layer_le hn T
  change 2*connectedClass T 5 4≤totalLayer G 5 at p5
  change totalLayer G 5≤1*totalLayer G 4 at g
  rw [p4] at g
  omega
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fifth_odd_budget
#print axioms PolygonShell.Fifth.fifth_chain
