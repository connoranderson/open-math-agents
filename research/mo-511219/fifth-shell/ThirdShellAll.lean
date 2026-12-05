import DualBudget
import DualDegreeCounts
import TreeShapeCounts

/-! Strict third-shell log-concavity at every root, for polygons with at least
six vertices. The mathematical result is due to qingzhumengxiao,
"Strict log-concavity at the third flip-distance shell" (2612.00723). -/
open Classical Finset OMA.S_mo_511219 AssocFar AssocThird.Tree
namespace PolygonShell

theorem dual_tree_budget {n : ℕ} (hn : 3≤n) (T : Tri n) (rank : 3≤T.val.card) : TreeBudget T := by
  apply budget_of_supports hn T rank (AssocDual.native_adjacent T) (AssocDual.native_stars hn T)
  · rw [AssocDual.tripleClass_eq]
    exact (three_path_count (AssocDual.graph T) (AssocDual.isTree hn T)).symm
  · rw [AssocDual.fourPaths_eq]
    exact (four_path_count (AssocDual.graph T) (AssocDual.isTree hn T)).symm

theorem all_roots_third {n : ℕ} (hn : 3≤n) (T : Tri n) :
    s n T 2*s n T 4 ≤ s n T 3^2 :=
  third_weak hn T (dual_tree_budget hn T)

theorem all_roots_third_strict {n : ℕ} (hn : 6≤n) (T : Tri n) :
    s n T 2*s n T 4 < s n T 3^2 := by
  have h3 : 3≤n := by omega
  have size := AssocEnum.size_tri (by omega : 2≤n) T
  have rank : 3≤T.val.card := by omega
  exact third_strict h3 T rank (dual_tree_budget h3 T rank)
end PolygonShell
#print axioms PolygonShell.all_roots_third
#print axioms PolygonShell.all_roots_third_strict
