import SecondShellAll
import SecondShellStrictScalar
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

/-- The second log-concavity comparison is strict for every triangulation of a
polygon with at least five vertices. -/
theorem all_roots_strict_second {n : ℕ} (hn : 5≤n) (T : Tri n) :
    s n T 1 * s n T 3 < (s n T 2)^2 := by
  classical
  have base : 2≤n := by omega
  let E:=conflictPairs T
  let C:=RankThree.connected T.val E
  have sub : E⊆T.val.powersetCard 2 := filter_subset ..
  have size:=AssocEnum.size_tri base T
  have fst:=(first_shell_counts base T).2.1
  rw [fst,←size]
  apply second_shell_scalar_strict T.val.card E.card C.card (s n T 2) (s n T 3) (by omega)
  · simpa only [card_powersetCard] using card_le_card sub
  · intro seven
    have used:=conflict_incidence_bound T
    have room:=occupied_pair_capacity T
    have live : (occupiedVertices T).card≠0 := by
      intro dead
      rw [dead,show (0:ℕ).choose 2=0 from rfl,seven] at room
      omega
    change (conflictPairs T).card≤13
    omega
  · exact eight_conflicts_le_eleven T
  · exact RankThree.connected_sparse (connected_conflict_edge T)
  · exact RankThree.connected_twice sub
  · exact (two_shell_exact base T).ge
  · apply (third_shell_bound base T).trans
    change (∑A∈T.val.powersetCard 3,(1+RankThree.count E A+2*(if 2≤RankThree.count E A then 1 else 0))) ≤
      T.val.card.choose 3+E.card*(T.val.card-2)+2*C.card
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_powersetCard,
      RankThree.sum_triples sub,←mul_sum,Finset.sum_boole]
    exact le_rfl

theorem strict_second_iff {n : ℕ} (hn : 2≤n) (T : Tri n) :
    s n T 1 * s n T 3 < (s n T 2)^2 ↔ 5≤n := by
  refine ⟨fun strict=>?_,fun h=>all_roots_strict_second h T⟩
  by_contra! small
  have bound:=(first_shell_counts hn T).2.2
  rw [show n-4=0 by omega,Nat.mul_zero] at bound
  have zero : s n T 2=0 := by omega
  simp [zero] at strict

theorem strict_first_iff {n : ℕ} (hn : 2≤n) (T : Tri n) :
    s n T 0 * s n T 2 < (s n T 1)^2 ↔ 4≤n := by
  obtain ⟨z,o,bound⟩:=first_shell_counts hn T
  rw [z,o,one_mul,pow_two]
  constructor
  · intro strict
    by_contra! low
    simp [show n-3=0 by omega] at strict
  · intro high
    exact lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

#print axioms all_roots_strict_second
#print axioms strict_first_iff
#print axioms strict_second_iff
end AssocFar
