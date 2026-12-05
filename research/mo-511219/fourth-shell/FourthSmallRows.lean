import SmallPolygonShells
import OctagonData

open Finset OMA.S_mo_511219
namespace PolygonShell

theorem fourth_small_weak {n : ℕ} (hn : 3≤n) (sm : n≤6) (T : Tri n) :
    s n T 3*s n T 5 ≤ (s n T 4)^2 := by
  by_cases six : n=6
  · subst n
    obtain ⟨i,rfl⟩ := HexagonChart.chart.vertex_bijective.2 T
    have zero : ∀i,HexagonChart.chart.shellCount i 5=0 := by decide
    rw [HexagonChart.chart.shell_eq i 5,zero,mul_zero]
    exact Nat.zero_le _
  · have rk:=AssocEnum.size_tri (by omega : 2≤n) T
    have third : s n T 3=0 := by
      rw [AssocFar.shell_decomposed (by omega : 2≤n) T 3 (by decide),
        powersetCard_eq_empty.mpr (by omega : T.val.card<3)]
      simp
    rw [third,zero_mul]
    exact Nat.zero_le _

theorem fourth_seven_strict (T : Tri 7) : s 7 T 3*s 7 T 5 < (s 7 T 4)^2 := by
  apply Heptagon.strict_shell T 4 (by decide)
  obtain ⟨i,rfl⟩:=HeptagonChart.chart.vertex_bijective.2 T
  rw [HeptagonChart.chart.shell_eq]
  exact (by decide : ∀i,0<HeptagonChart.chart.shellCount i 4) i

namespace Octagon

def wholeCount (i : Fin 132) (k : ℕ) := (univ.filter (fun j=>dist i j=k)).card

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem fourth_rows : ∀i : Fin 132,
    wholeCount i 3 * wholeCount i 5 + 211 ≤ (wholeCount i 4)^2 := by decide

end Octagon
end PolygonShell
#print axioms PolygonShell.fourth_small_weak
#print axioms PolygonShell.fourth_seven_strict
#print axioms PolygonShell.Octagon.fourth_rows
