import DominatedDegreeReduction
import NeighborhoodCover

/-!
# Punctured graphs in the residual case of Erdős 128

At the orders produced by the reduction, any counterexample stays a
counterexample after deleting the sharp minimum-degree vertex and any one
of its neighbors. Hence every such deletion leaves a four-cycle and a
vertex of degree at most one third of the remaining order whose open
neighborhood is maximal under inclusion. If the dominator is at most two
degrees above the minimum, the same obstructions survive deleting both
vertices and any two common neighbors.
-/

namespace Erdos128PairDeletion

open SimpleGraph Finset

/-- Density, independence and local obstructions in the remaining graph.
Every bound is measured using that graph's own order. -/
def CoreObstructions {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  73*(Fintype.card V)^2 < 800*G.edgeSet.ncard ∧
  (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*Fintype.card V) ∧
  (∃ x y z w : V, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) ∧
  ∃ u : V, 3*(G.neighborSet u).ncard ≤ Fintype.card V ∧
    ∀ w, G.neighborSet u ⊆ G.neighborSet w → G.neighborSet u = G.neighborSet w

private theorem obstructions_of_bad {V : Type} [Fintype V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) (bad : ¬Sparse G) : CoreObstructions G := by
  have low := maximal_low G htf bad
  unfold Sparse at bad
  push Not at bad
  exact ⟨OMA.R_Erdos128_erdos_128_R2.eight_hundred_mul_edges_gt G htf bad,
    OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G htf bad,
    OMA.R_Erdos128_erdos_128_R2.exists_fourCycle G htf bad,low⟩

theorem every_puncture {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) (bad : ¬Sparse G) {a : V}
    (hn : 100 ∣ Fintype.card V) (hd : (G.neighborSet a).ncard ≤ sharpDegree (Fintype.card V))
    (c : V) (hac : G.Adj a c) : CoreObstructions (G.induce (remainder a c : Set V)) := by
  let H := G.induce (remainder a c : Set V)
  have hb : ¬Sparse H := fun h => bad (sharp_hundred_lift G hac hn hd h)
  have ht : H.CliqueFree 3 := (G.cliqueFree_induce_iff _ _).mpr htf.cliqueFreeOn
  exact obstructions_of_bad H ht hb

/-- A dominator no more than two degrees above the sharp minimum can be
removed as well, together with any two distinct neighbors of the minimum. -/
theorem near_dominator_puncture {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) (bad : ¬Sparse G) {a b : V} (hab : a ≠ b)
    (hsub : G.neighborSet a ⊆ G.neighborSet b)
    (hd : (G.neighborSet a).ncard = sharpDegree (Fintype.card V))
    (k : ℕ) (hn : Fintype.card V = 100*k) (hb : (G.neighborSet b).ncard ≤ 8*k+3)
    (c d : V) (hc : G.Adj a c) (hd' : G.Adj a d) (hcd : c ≠ d) :
    CoreObstructions (G.induce (↑(({a,b,c,d} : Finset V)ᶜ) : Set V)) := by
  have hsum : (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤ 16*k+4 := by
    rw [hd,hn]
    unfold sharpDegree
    omega
  apply obstructions_of_bad _ ((G.cliqueFree_induce_iff _ _).mpr htf.cliqueFreeOn)
  exact fun sparse => bad (lift_dominated_four G hab hsub hc hd' hcd k hn hsum sparse)

def Residual : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    100 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    ∀ a b : V, a ≠ b → G.neighborSet a ⊆ G.neighborSet b →
    (G.neighborSet a).ncard = sharpDegree (Fintype.card V) →
    (∀ u : V, u ≠ a → (G.neighborSet a).ncard < (G.neighborSet u).ncard) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23*#I+2*Fintype.card V < 25*({x | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ u : V, u ≠ a ∧ 3*(G.neighborSet u).ncard ≤ Fintype.card V ∧
      ∀ w, G.neighborSet u ⊆ G.neighborSet w → G.neighborSet u = G.neighborSet w) →
    (∀ c : V, G.Adj a c → CoreObstructions (G.induce (remainder a c : Set V))) →
    (∀ k : ℕ, Fintype.card V = 100*k → (G.neighborSet b).ncard ≤ 8*k+3 →
      ∀ c d : V, G.Adj a c → G.Adj a d → c ≠ d →
        CoreObstructions (G.induce (↑(({a,b,c,d} : Finset V)ᶜ) : Set V))) →
    Sparse G

theorem residual_iff_erdos128 : Residual ↔ type_of% @Erdos128.erdos_128 := by
  classical
  constructor
  · intro remaining
    apply Erdos128Chromatic.dominated_minimum_iff_erdos128.mp
    intro V _ G ht hn hχ hlarge ⟨a,b,hab,hsub,hd,hu⟩ he hm hr
    change Sparse G
    by_contra bad
    exact bad (remaining V G ht hn hχ hlarge a b hab hsub hd hu he hm hr
      (second_low G ht bad hsub (hu b hab.symm)) (every_puncture G ht bad hn hd.le)
      (near_dominator_puncture G ht bad hab hsub hd))
  · intro h V _ _ G ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    unfold Sparse
    by_contra! bad
    exact h V G bad ht

end Erdos128PairDeletion
