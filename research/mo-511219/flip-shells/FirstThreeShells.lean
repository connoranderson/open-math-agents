import ThirdShellAll
import StrictSecondShell

/-! The first three log-concavity comparisons in the flip graph of every
convex polygon, with the exact threshold for strict inequality. -/
open Finset OMA.S_mo_511219
namespace PolygonShell

theorem strict_third_iff {n : ℕ} (hn : 3≤n) (T : Tri n) :
    s n T 2*s n T 4 < s n T 3^2 ↔ 6≤n := by
  refine ⟨fun h => ?_, fun h => all_roots_third_strict h T⟩
  by_contra! small
  have h2 : 2≤n := by omega
  have rank := AssocEnum.size_tri h2 T
  have b := AssocFar.third_shell_bound h2 T
  rw [powersetCard_eq_empty.mpr (by omega : T.val.card<3)] at b
  simp only [sum_empty] at b
  have z : s n T 3=0 := by omega
  simp [z] at h

theorem first_three {n k : ℕ} (hn : 3≤n) (T : Tri n) (lo : 1≤k) (hi : k≤3) :
    s n T (k-1)*s n T (k+1) ≤ s n T k^2 ∧
    (s n T (k-1)*s n T (k+1) < s n T k^2 ↔ k+3≤n) := by
  have h2 : 2≤n := by omega
  interval_cases k
  · exact ⟨AssocMarked.all_roots_first_log_concavity h2 T, AssocFar.strict_first_iff h2 T⟩
  · exact ⟨AssocFar.all_roots_second_log_concavity h2 T, AssocFar.strict_second_iff h2 T⟩
  · exact ⟨all_roots_third hn T, strict_third_iff hn T⟩

end PolygonShell
#print axioms PolygonShell.strict_third_iff
#print axioms PolygonShell.first_three
