import ShellFibers
import RankThreeIncidence
import ThreeOrders
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

private theorem triple_pairs {α : Type*} [DecidableEq α] {a b c : α}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ({a,b,c} : Finset α).powersetCard 2={{a,b},{a,c},{b,c}} := by
  ext Q
  simp only [mem_powersetCard,mem_insert,mem_singleton]
  constructor
  · rintro ⟨sub,qcard⟩
    obtain ⟨x,y,xy,rfl⟩:=card_eq_two.mp qcard
    have hx:=sub (mem_insert_self x {y})
    have hy:=sub (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with h|h|h <;> subst y <;>
      first | exact (xy rfl).elim | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) |
        exact .inl (Finset.pair_comm _ _) | exact .inr (.inl (Finset.pair_comm _ _)) | exact .inr (.inr (Finset.pair_comm _ _))
  · rintro (rfl|rfl|rfl)
    all_goals
      constructor
      · intro x mem;simp only [mem_insert,mem_singleton] at mem ⊢;tauto
      · exact card_pair (by assumption)

theorem triple_edge_count {n : ℕ} {T : Tri n} {a b c : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (hc : c∈T.val) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    RankThree.count (conflictPairs T) {a,b,c} =
      (if Crosses (replacement T a) (replacement T b) then 1 else 0) +
      (if Crosses (replacement T a) (replacement T c) then 1 else 0) +
      (if Crosses (replacement T b) (replacement T c) then 1 else 0) := by
  classical
  have eq : (conflictPairs T).filter (·⊆{a,b,c}) =
      (({a,b,c}:Finset _).powersetCard 2).filter (·∈conflictPairs T) := by
    ext A;simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨inE,sub⟩
      exact ⟨⟨sub,(mem_powersetCard.mp (mem_filter.mp inE).1).2⟩,inE⟩
    · rintro ⟨⟨sub,_⟩,inE⟩;exact ⟨inE,sub⟩
  have nab : ({a,b}:Finset _)≠{a,c} := by
    intro h
    have z : b∈({a,c}:Finset _) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    simp [ab.symm,bc] at z
  have nac : ({a,b}:Finset _)≠{b,c} := by
    intro h
    have z : a∈({b,c}:Finset _) := h ▸ mem_insert_self ..
    simp [ab,ac] at z
  have nbc : ({a,c}:Finset _)≠{b,c} := by
    intro h
    have z : a∈({b,c}:Finset _) := h ▸ mem_insert_self ..
    simp [ab,ac] at z
  rw [RankThree.count,eq,triple_pairs ab ac bc,card_filter]
  have nfirst : ({a,b}:Finset _) ∉ ({{a,c},{b,c}} : Finset (Finset _)) := by
    simpa only [mem_insert,mem_singleton,not_or] using And.intro nab nac
  have nsecond : ({a,c}:Finset _) ∉ ({{b,c}} : Finset (Finset _)) := notMem_singleton.mpr nbc
  rw [sum_insert nfirst,sum_insert nsecond,sum_singleton]
  simp only [pair_conflict_iff ha hb ab,pair_conflict_iff ha hc ac,
    pair_conflict_iff hb hc bc,Nat.add_assoc]

theorem triple_fiber_le_orders {n : ℕ} (hn : 2≤n) (T : Tri n) {a b c : Diag n}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    Set.ncard {V : Tri n | ((assoc n).Reachable T V ∧ (assoc n).dist T V=3) ∧ T.val \ V.val={a,b,c}} ≤
      (threeOrders T a b c).card := by
  rw [←Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun V h=>threeOrders_mem hn ab ac bc h.2 h.1.1 h.1.2)

#print axioms triple_edge_count
#print axioms triple_fiber_le_orders
end AssocFar
