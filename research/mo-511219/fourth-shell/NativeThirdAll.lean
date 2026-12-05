import ThirdNative
import ThirdShellSmall

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell

/-- Incidences of the triangle dual used by the small-rank and large-rank bounds. -/
structure TreeBudget {n : ℕ} (T : Tri n) : Prop where
  pairs : (conflictPairs T).card=T.val.card-1+tripleClass T 3
  stars : 2*tripleClass T 3≤T.val.card-1
  paths : tripleClass T 2≤T.val.card-2+3*tripleClass T 3
  endpoints : fourPaths T+(conflictPairs T).card+tripleClass T 2≤T.val.card.choose 2
  extensions : fourPaths T≤2*tripleClass T 2
  chain : tripleClass T 3=0 → fourPaths T≤tripleClass T 2

theorem third_strict {n : ℕ} (hn : 3≤n) (T : Tri n) (rank : 3≤T.val.card) (tree : TreeBudget T) :
    s n T 2*s n T 4<s n T 3^2 := by
  by_cases big : 10≤T.val.card
  · exact third_of_large_tree hn T big tree.pairs tree.stars tree.paths tree.extensions
  have two:=two_shell_exact (by omega : 2≤n) T
  have s₂ : (s n T 2:ℤ)=T.val.card.choose 2+((conflictPairs T).card:ℤ) := by exact_mod_cast two
  have done:=AssocThird.Small.strict T.val.card (conflictPairs T).card (tripleClass T 3) (tripleClass T 2) (fourPaths T)
    (totalE T) (s n T 2) (s n T 3) (s n T 4) rank (by omega) tree.pairs tree.stars tree.paths
    tree.endpoints tree.extensions tree.chain (four_paths_small T) (sum_E_lower hn T) (sum_E_bounds hn T).2
    s₂ (shell_three_exact hn T (by omega)) (shell_four_bound hn T rank)
  exact_mod_cast done

theorem third_weak {n : ℕ} (hn : 3≤n) (T : Tri n) (tree : 3≤T.val.card → TreeBudget T) :
    s n T 2*s n T 4 ≤ s n T 3^2 := by
  by_cases rank : 3≤T.val.card
  · exact (third_strict hn T rank (tree rank)).le
  · rw [small_rank_four_zero hn T (by omega),mul_zero]
    exact Nat.zero_le _

end PolygonShell
#print axioms PolygonShell.third_strict
#print axioms PolygonShell.third_weak
