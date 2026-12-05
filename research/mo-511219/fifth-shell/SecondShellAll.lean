import TripleIndex
import ConflictTripleBounds
import FirstShell
import IncidentBudget

/-! Exact rank-two shells and rank-three bounds for an arbitrary triangulation.
Sudharsan Rajendiran posed MathOverflow 511219. @manolosake previously proved the
second-shell inequality in board note 469743, cited in the third-shell paper
iis:2612.00723. The Lean proof here is independent. -/
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

private theorem triple_order_bound {n : ℕ} {T : Tri n} {a b c : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (hc : c∈T.val) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (threeOrders T a b c).card ≤
      1+RankThree.count (conflictPairs T) {a,b,c}+
        2*(if 2≤RankThree.count (conflictPairs T) {a,b,c} then 1 else 0) := by
  classical
  rw [triple_edge_count ha hb hc ab ac bc]
  by_cases pab : Crosses (replacement T a) (replacement T b) <;>
    by_cases pac : Crosses (replacement T a) (replacement T c) <;>
      by_cases pbc : Crosses (replacement T b) (replacement T c) <;> norm_num [pab,pac,pbc]
  · exact orders_six T a b c
  · rw [threeOrders_rotate T a b c]
    exact threeOrders_one_clear hb hc bc pbc
  · rw [threeOrders_rotate T a b c,threeOrders_rotate T b c a]
    exact threeOrders_one_clear hc ha ac.symm (fun h=>pac h.symm)
  · exact threeOrders_isolated ha hb hc ab ac bc pac pbc
  · exact threeOrders_one_clear ha hb ab pab
  · rw [threeOrders_rotate T a b c,threeOrders_rotate T b c a]
    exact threeOrders_isolated hc ha hb ac.symm bc.symm ab (fun h=>pbc h.symm) pab
  · rw [threeOrders_rotate T a b c]
    exact threeOrders_isolated hb hc ha bc ab.symm ac.symm (fun h=>pab h.symm) (fun h=>pac h.symm)
  · exact threeOrders_clean ha hb hc ab ac bc pab pac pbc

theorem third_shell_bound {n : ℕ} (hn : 2≤n) (T : Tri n) :
    s n T 3 ≤ ∑ A∈T.val.powersetCard 3, (1+RankThree.count (conflictPairs T) A+
      2*(if 2≤RankThree.count (conflictPairs T) A then 1 else 0)) := by
  rw [shell_decomposed hn T 3 (by decide)]
  apply sum_le_sum
  intro A hA
  obtain ⟨sub,card⟩:=mem_powersetCard.mp hA
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp card
  have ha := sub (mem_insert_self a _)
  have hb := sub (mem_insert_of_mem (mem_insert_self b _))
  have hc := sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  exact (triple_fiber_le_orders hn T ab ac bc).trans (triple_order_bound ha hb hc ab ac bc)

theorem second_log_from_eleven {n : ℕ} (hn : 2≤n) (T : Tri n)
    (eleven : n=11 → (conflictPairs T).card≤12) :
    s n T 1 * s n T 3 ≤ (s n T 2)^2 := by
  classical
  let E:=conflictPairs T
  let C:=RankThree.connected T.val E
  have sub : E⊆T.val.powersetCard 2 := filter_subset .. 
  have size:=AssocEnum.size_tri hn T
  have fst := (first_shell_counts hn T).2.1
  rw [fst,←size]
  apply second_shell_scalar_eight T.val.card E.card C.card (s n T 2) (s n T 3)
  · simpa only [card_powersetCard] using card_le_card sub
  · intro eight;exact eleven (by omega)
  · exact RankThree.connected_sparse (connected_conflict_edge T)
  · exact RankThree.connected_twice sub
  · exact (two_shell_exact hn T).ge
  · apply (third_shell_bound hn T).trans
    change (∑A∈T.val.powersetCard 3,(1+RankThree.count E A+2*(if 2≤RankThree.count E A then 1 else 0))) ≤
      T.val.card.choose 3+E.card*(T.val.card-2)+2*C.card
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_powersetCard,
      RankThree.sum_triples sub,←mul_sum,Finset.sum_boole]
    exact le_rfl

theorem second_log_outside_eleven {n : ℕ} (hn : 2≤n) (ne : n≠11) (T : Tri n) :
    s n T 1 * s n T 3 ≤ (s n T 2)^2 := second_log_from_eleven hn T (fun eq=>(ne eq).elim)

theorem all_roots_second_log_concavity {n : ℕ} (hn : 2≤n) (T : Tri n) :
    s n T 1 * s n T 3 ≤ (s n T 2)^2 := by
  apply second_log_from_eleven hn T
  rintro rfl
  exact eleven_conflicts_le_twelve T

#print axioms third_shell_bound
#print axioms second_log_from_eleven
#print axioms second_log_outside_eleven
#print axioms all_roots_second_log_concavity
end AssocFar
