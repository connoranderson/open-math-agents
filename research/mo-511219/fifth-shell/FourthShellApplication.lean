import FourthShellInteger
import FourthQuarticLower
import FourthForks
import ThirdShellAll

open Finset OMA.S_mo_511219 AssocFar
namespace PolygonShell.Fifth

noncomputable def upperFive {n : ℕ} (T : Tri n) : ℤ :=
  AssocFourth.Small.fifth T.val.card (conflictPairs T).card (tripleClass T 3)
    (tripleClass T 2) (fourPaths T) (totalE T) + ((T.val.card:ℤ)-4)*totalZ T

theorem fourth_strict_of_five {n : ℕ} (hn : 17≤n) (T : Tri n)
    (five : (s n T 5:ℤ)≤upperFive T) : s n T 3*s n T 5<s n T 4^2 := by
  have h3 : 3≤n := by omega
  have size := AssocEnum.size_tri (by omega : 2≤n) T
  have rank : 14≤T.val.card := by omega
  have budget := dual_tree_budget h3 T (by omega)
  have z₀ := totalZ_lower h3 T
  have forks := four_forks_le h3 T
  have zl : -6*(tripleClass T 3:ℤ)≤totalZ T := by omega
  have result := AssocFourth.integer_bounds T.val.card (conflictPairs T).card
    (tripleClass T 3) (tripleClass T 2) (fourPaths T) (totalE T) (totalZ T)
    (s n T 3) (s n T 4) (s n T 5) rank budget.pairs budget.stars budget.paths
    budget.endpoints budget.extensions budget.chain (four_paths_small T)
    (sum_E_lower h3 T) (sum_E_bounds h3 T).2 zl (sum_quartic_bound h3 T) (by positivity)
    (shell_three_exact h3 T (by omega)) (shell_four_exact h3 T (by omega)) five
  exact_mod_cast result
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fourth_strict_of_five
