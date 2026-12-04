import OMAReductions.R_Erdos128_erdos_128_R3
import OMAReductions.R_Erdos128_erdos_128_R2

/-!
# Lifting sparse halves after deleting an edge incident to a low-degree vertex

For an edge ac, remove both endpoints and add a back to a sparse half of the
remaining graph. The calculation uses the integer budget floor(n²/50).
At the sharp R3 degree, the extension can fall short by at most one edge.
-/

namespace Erdos128PairDeletion

open Finset SimpleGraph

abbrev Sparse {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
    50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

def budget (n : ℕ) := n^2 / 50

def sharpDegree (n : ℕ) := (2*n+23)/25+1

/-- Removing distinct vertices a,c gives a graph of order n−2. -/
def remainder {V : Type} [Fintype V] [DecidableEq V] (a c : V) : Finset V :=
  ({a,c} : Finset V)ᶜ

private theorem card_remainder {V : Type} [Fintype V] [DecidableEq V] {a c : V}
    (h : a ≠ c) : #(remainder a c)+2=Fintype.card V := by
  have hu := Finset.card_add_card_compl ({a,c} : Finset V)
  simpa [remainder,Finset.card_pair h,Nat.add_comm] using hu

private theorem incident_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) {a : V} (ha : a ∉ T) :
    (G.induce (↑(insert a T) : Set V)).edgeSet.ncard =
      (G.induce (↑T : Set V)).edgeSet.ncard + #(T.filter (G.Adj a)) := by
  have hd : Disjoint ({a} : Finset V) T := by simpa using ha
  have hi : ∀ x ∈ ({a} : Finset V), ∀ y ∈ ({a} : Finset V), ¬G.Adj x y := by simp
  have hx := OMA.R_Erdos128_erdos_128_R3.sum_adj_union_indep G hd hi
  rw [← OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard,
    ← OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard] at hx
  have hsum : (∑ w ∈ T, #(({a} : Finset V).filter (G.Adj w))) = #(T.filter (G.Adj a)) := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : G.Adj a w
    · rw [Finset.filter_eq_self.mpr (fun z hz => (Finset.mem_singleton.mp hz) ▸ h.symm)]
      simp [h]
    · have hw : ¬G.Adj w a := fun p => h p.symm
      simp [h,hw]
  rw [hsum,Finset.singleton_union] at hx
  omega

/-- A root that misses the half costs exactly its number of neighbors in it. -/
theorem lift_at {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a c : V} (hac : G.Adj a c) (T : Finset V)
    (hT : T ⊆ remainder a c) (hsize : 2*#T+1 ≥ #(remainder a c))
    (hcost : (G.induce (↑T : Set V)).edgeSet.ncard + #(T.filter (G.Adj a))
      ≤ budget (Fintype.card V)) : Sparse G := by
  have ha : a ∉ T := fun h => (Finset.mem_compl.mp (hT h)) (by simp)
  have hn := card_remainder hac.ne
  refine ⟨(↑(insert a T) : Set V),?_,?_⟩
  · rw [Set.ncard_coe_finset,Finset.card_insert_of_notMem ha]; omega
  · rw [incident_count G T ha]
    unfold budget at hcost
    omega

private theorem outside_neighbor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a c : V} (hac : G.Adj a c) {T : Finset V} (hT : T ⊆ remainder a c) :
    #(T.filter (G.Adj a))+1 ≤ (G.neighborSet a).ncard := by
  have hc : c ∉ T := fun h => (Finset.mem_compl.mp (hT h)) (by simp)
  have hcf : c ∉ T.filter (G.Adj a) := fun h => hc (Finset.mem_filter.mp h).1
  have hs : insert c (T.filter (G.Adj a)) ⊆ G.neighborFinset a := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hp
    · exact (G.mem_neighborFinset _ _).mpr hac
    · exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hp).2
  have he := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hcf] at he
  simpa [SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card'] using he

/-- This applies in every finite graph, independently of triangle-freeness. -/
theorem lift_from_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {a c : V} (hac : G.Adj a c)
    (hdeg : (G.neighborSet a).ncard + budget (Fintype.card V-2) ≤ budget (Fintype.card V)+1)
    (h : Sparse (G.induce (remainder a c : Set V))) : Sparse G := by
  classical
  obtain ⟨T,ht,hsize,he⟩ := OMA.R_Erdos128_erdos_128_R3.lift_half G (remainder a c) h
  have hn := card_remainder hac.ne
  have hc := outside_neighbor G hac ht
  apply lift_at G hac T ht hsize
  have hk : (G.induce (↑T : Set V)).edgeSet.ncard ≤ budget (Fintype.card V-2) := by
    unfold budget
    rw [show Fintype.card V-2 = #(remainder a c) by omega]
    omega
  omega

/-- On writing n=m+2, the real budget difference is (2m+2)/25.
Rounding can increase its floor by one. -/
theorem budget_step (m : ℕ) :
    budget m + (2*m+2)/25 ≤ budget (m+2) ∧
    budget (m+2) ≤ budget m + (2*m+2)/25+1 := by
  unfold budget
  rw [show (m+2)^2=m^2+2*(2*m+2) by ring]
  omega

theorem sharp_step (m : ℕ) : sharpDegree (m+2) = (2*m+2)/25+2 := by
  unfold sharpDegree
  omega

theorem hundred_step (k : ℕ) :
    sharpDegree (100*(k+1)) + budget (100*(k+1)-2) = budget (100*(k+1))+1 := by
  unfold budget sharpDegree
  rw [show 100*(k+1)-2=100*k+98 by omega,
      show (100*k+98)^2=50*(200*k^2+392*k+192)+4 by ring,
      show (100*(k+1))^2=50*(200*k^2+400*k+200) by ring]
  omega

theorem sharp_hundred_lift {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {a c : V} (hac : G.Adj a c) (hn : 100 ∣ Fintype.card V)
    (hd : (G.neighborSet a).ncard ≤ sharpDegree (Fintype.card V))
    (h : Sparse (G.induce (remainder a c : Set V))) : Sparse G := by
  apply lift_from_pair G hac _ h
  obtain ⟨k,hk⟩ := hn
  obtain _|k := k
  · have hc := card_remainder hac.ne
    omega
  · rw [hk] at hd ⊢
    have he := hundred_step k
    omega

/-- The exact obstruction when a sparse half of the punctured graph fails to
extend. It spends the whole smaller budget, and contains every other neighbor
of the root. This applies to every sparse half of that puncture. -/
theorem forced_neighbors {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a c : V} (hac : G.Adj a c)
    (hd : (G.neighborSet a).ncard = sharpDegree (Fintype.card V))
    (bad : ¬ Sparse G) (T : Finset V) (hT : T ⊆ remainder a c)
    (hs : 2*#T+1 ≥ #(remainder a c))
    (he : (G.induce (↑T : Set V)).edgeSet.ncard ≤ budget (#(remainder a c))) :
    (G.induce (↑T : Set V)).edgeSet.ncard = budget (#(remainder a c)) ∧
    (G.neighborFinset a).erase c ⊆ T ∧
    budget (Fintype.card V) = budget (#(remainder a c)) + (G.neighborSet a).ncard - 2 := by
  classical
  let r := #(remainder a c)
  have hn : r+2 = Fintype.card V := card_remainder hac.ne
  have hb : budget (Fintype.card V) <
      (G.induce (↑T : Set V)).edgeSet.ncard + #(T.filter (G.Adj a)) := by
    by_contra! h
    exact bad (lift_at G hac T hT hs h)
  have step := (budget_step r).1
  have ds := sharp_step r
  rw [hn] at step ds
  have cap := outside_neighbor G hac hT
  change _ ≤ budget r at he
  have eq : #(T.filter (G.Adj a))+1 = (G.neighborSet a).ncard := by omega
  refine ⟨by change _ = budget r; omega,?_,by change _ = budget r + _ - 2; omega⟩
  have hc : c ∉ T := fun h => (Finset.mem_compl.mp (hT h)) (by simp)
  have inc : T.filter (G.Adj a) ⊆ (G.neighborFinset a).erase c := by
    intro x hx
    obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => hc (e ▸ hx),(G.mem_neighborFinset _ _).mpr hax⟩
  have card := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr hac)
  have hnbr : #(G.neighborFinset a) = (G.neighborSet a).ncard := by
    simp [SimpleGraph.neighborFinset_def,Set.ncard_eq_toFinset_card']
  have full := Finset.eq_of_subset_of_card_le inc (by omega)
  rw [← full]
  exact Finset.filter_subset _ _

/-- Test the rounding exception without squaring n: take the carry when the two
remainders, for the old budget and for the enlargement, are added. -/
theorem sharp_lifts_iff_carry (r : ℕ) :
    sharpDegree (r+2) + budget r ≤ budget (r+2)+1 ↔
      50 ≤ r^2 % 50 + (4*r+4)%50 := by
  unfold budget sharpDegree
  rw [show (r+2)^2=r^2+(4*r+4) by ring]
  omega


/-- If the puncture has no four-cycle, the R2 sparse-half theorem for girth
at least five supplies the required half. -/
theorem sparse_of_four_cycle_free_puncture {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (htf : G.CliqueFree 3) {a c : V} (hac : G.Adj a c)
    (hn : 100 ∣ Fintype.card V) (hd : (G.neighborSet a).ncard ≤ sharpDegree (Fintype.card V))
    (noC4 : let R := (remainder a c : Set V)
            let H := G.induce R
            ¬ ∃ u v w z : R, u ≠ w ∧ v ≠ z ∧ H.Adj u v ∧ H.Adj v w ∧ H.Adj w z ∧ H.Adj z u) :
    Sparse G := by
  apply sharp_hundred_lift G hac hn hd
  by_contra bad
  unfold Sparse at bad
  push Not at bad
  exact noC4 (OMA.R_Erdos128_erdos_128_R2.exists_fourCycle _
    ((G.cliqueFree_induce_iff _ _).mpr htf.cliqueFreeOn) bad)


/-- With two distinct neighbors outside the candidate set, at least two
incident edges are saved. -/
private theorem misses_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v c d : V} (hc : G.Adj v c) (hd : G.Adj v d) (hcd : c ≠ d)
    (T : Finset V) (cn : c ∉ T) (dn : d ∉ T) :
    #(T.filter (G.Adj v))+2 ≤ (G.neighborSet v).ncard := by
  let A := T.filter (G.Adj v)
  have ca : c ∉ A := fun h => cn (Finset.mem_filter.mp h).1
  have da : d ∉ insert c A := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact hcd h.symm
    · exact dn (Finset.mem_filter.mp h).1
  have sub : insert d (insert c A) ⊆ G.neighborFinset v := by
    intro x hx
    rw [G.mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hd
    rcases Finset.mem_insert.mp h with rfl|h
    · exact hc
    exact (Finset.mem_filter.mp h).2
  have hh := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem da,Finset.card_insert_of_notMem ca] at hh
  have hn : #(G.neighborFinset v) = (G.neighborSet v).ncard := by
    simp [SimpleGraph.neighborFinset_def,Set.ncard_eq_toFinset_card']
  rw [hn] at hh
  change #A+2 ≤ _
  omega

/-- Delete the dominated pair together with any two distinct common neighbors.
At order 100k the smaller budget is exactly 16k less. Thus it is enough that
the two root degrees add up to at most 16k+4. -/
theorem lift_dominated_four {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {a b c d : V} (hab : a ≠ b) (dom : G.neighborSet a ⊆ G.neighborSet b)
    (hc : G.Adj a c) (hd : G.Adj a d) (hcd : c ≠ d) (k : ℕ)
    (hn : Fintype.card V = 100*k)
    (hsum : (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤ 16*k+4)
    (core : let R := ({a,b,c,d} : Finset V)ᶜ
            Sparse (G.induce (R : Set V))) : Sparse G := by
  classical
  have hbc : G.Adj b c := dom hc
  have hbd : G.Adj b d := dom hd
  have hnab : ¬G.Adj a b := fun h => G.irrefl (show G.Adj b b from dom h)
  let R := ({a,b,c,d} : Finset V)ᶜ
  have four : #({a,b,c,d} : Finset V)=4 := by
    simp [hab,hc.ne,hd.ne,hbc.ne,hbd.ne,hcd]
  have hr : #R+4=Fintype.card V := by
    have h := Finset.card_add_card_compl ({a,b,c,d} : Finset V)
    rw [four] at h
    change 4+#R=Fintype.card V at h
    omega
  obtain ⟨T,hT,hsize,he⟩ := OMA.R_Erdos128_erdos_128_R3.lift_half G R core
  have haT : a ∉ T := fun h => (Finset.mem_compl.mp (hT h)) (by simp)
  have hbT : b ∉ insert a T := by
    intro h
    rcases Finset.mem_insert.mp h with e|hv
    · exact hab e.symm
    · exact (Finset.mem_compl.mp (hT hv)) (by simp)
  have hcT : c ∉ T := fun h => (Finset.mem_compl.mp (hT h)) (by simp)
  have hdT : d ∉ T := fun h => (Finset.mem_compl.mp (hT h)) (by simp)
  have haCost := misses_two G hc hd hcd T hcT hdT
  have hbCost := misses_two G hbc hbd hcd T hcT hdT
  have noextra : (insert a T).filter (G.Adj b) = T.filter (G.Adj b) := by
    rw [Finset.filter_insert]
    simp [show ¬G.Adj b a from fun h => hnab h.symm]
  have hpos : 0 < k := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have rj : #R = 100*j+96 := by omega
  have bound : budget (#R) + 16*(j+1) = budget (Fintype.card V) := by
    unfold budget
    rw [rj,hn,show (100*j+96)^2=50*(200*j^2+384*j+184)+16 by ring,
      show (100*(j+1))^2=50*(200*j^2+400*j+200) by ring]
    omega
  have hsmall : (G.induce (↑T : Set V)).edgeSet.ncard ≤ budget (#R) := by unfold budget; omega
  refine ⟨(↑(insert b (insert a T)) : Set V),?_,?_⟩
  · rw [Set.ncard_coe_finset,Finset.card_insert_of_notMem hbT,Finset.card_insert_of_notMem haT]
    omega
  · rw [incident_count G _ hbT, incident_count G _ haT,noextra]
    have hcost : (G.induce (↑T : Set V)).edgeSet.ncard + #(T.filter (G.Adj a)) +
        #(T.filter (G.Adj b)) ≤ budget (Fintype.card V) := by omega
    unfold budget at hcost
    omega

end Erdos128PairDeletion
