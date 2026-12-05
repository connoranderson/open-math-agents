import FourthTwelve
import FourthTreeCases
import Flip9Complete
import Flip10Complete
import FourthEquality
import FirstThreeShells

/-! The fourth log-concavity comparison for every rooted polygon triangulation,
including the equality cases below the uniform strictness threshold. -/
open OMA.S_mo_511219
namespace PolygonShell

theorem fourth_all {n : ℕ} (hn : 3≤n) (T : Tri n) :
    s n T 3*s n T 5≤(s n T 4)^2 ∧ (7≤n → s n T 3*s n T 5<(s n T 4)^2) := by
  by_cases sm : n≤8
  · exact fourth_small_polygons hn sm T
  have strict : s n T 3*s n T 5<(s n T 4)^2 := by
    rcases (by omega : n=9 ∨ n=10 ∨ n=11 ∨ 12≤n) with rfl|rfl|rfl|h
    · exact Finite9.fourth T
    · exact Finite10.fourth T
    · exact Fifth.fourth_eleven T
    · exact Fifth.fourth_from_twelve h T
  exact ⟨strict.le,fun _=>strict⟩

theorem fourth_strict_iff_occupied {n : ℕ} (hn : 3≤n) (T : Tri n) :
    s n T 3*s n T 5<(s n T 4)^2 ↔ 0<s n T 4 := by
  refine ⟨fun h=>?_,fun h=>?_⟩
  · by_contra! zero
    have z : s n T 4=0 := by omega
    simp [z] at h
  · rcases (by omega : n≤5 ∨ n=6 ∨ 7≤n) with small|rfl|large
    · rw [fourth_empty_small hn small T] at h
      omega
    · exact Hexagon.strict_shell T 4 (by decide) h
    · exact (fourth_all hn T).2 large

theorem fourth_equality_iff {n : ℕ} (hn : 3≤n) (T : Tri n) :
    s n T 3*s n T 5=(s n T 4)^2 ↔ n≤5 ∨ (n=6 ∧ IsFanRoot T) := by
  rcases (by omega : n≤5 ∨ n=6 ∨ 7≤n) with small|rfl|large
  · simp only [small,true_or,iff_true]
    have weak:=(fourth_all hn T).1
    rw [fourth_empty_small hn small T] at weak ⊢
    omega
  · simpa using hexagon_fourth_equality T
  · have strict:=(fourth_all hn T).2 large
    constructor <;> omega

theorem first_four {n k : ℕ} (hn : 3≤n) (T : Tri n) (lo : 1≤k) (hi : k≤4) :
    s n T (k-1)*s n T (k+1)≤(s n T k)^2 := by
  by_cases small : k≤3
  · exact (first_three hn T lo small).1
  · obtain rfl : k=4 := by omega
    exact (fourth_all hn T).1

end PolygonShell
#print axioms PolygonShell.fourth_all
#print axioms PolygonShell.fourth_strict_iff_occupied
#print axioms PolygonShell.fourth_equality_iff
#print axioms PolygonShell.first_four
