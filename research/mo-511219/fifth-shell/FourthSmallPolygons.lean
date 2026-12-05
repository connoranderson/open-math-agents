import FourthSmallRows
import OctagonTransfer

open Finset OMA.S_mo_511219
namespace PolygonShell
namespace Octagon

theorem shell_count (i : Fin 132) (k : ℕ) : s 8 (catalog.vertex i) k = wholeCount i k := by
  apply catalog.count_at
  intro j
  obtain ⟨reach,dt⟩:=metric i j
  exact ⟨fun h=>dt.symm.trans h.2,fun h=>⟨reach,dt.trans h⟩⟩

theorem fourth_margin (T : Tri 8) : s 8 T 3 * s 8 T 5 + 211 ≤ (s 8 T 4)^2 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  simpa only [shell_count] using fourth_rows i

set_option maxRecDepth 15000 in
theorem fourth_margin_attained : ∃T : Tri 8,s 8 T 3 * s 8 T 5 + 211 = (s 8 T 4)^2 := by
  refine ⟨catalog.vertex 8,?_⟩
  simp only [shell_count]
  decide

end Octagon

theorem fourth_small_polygons {n : ℕ} (hn : 3≤n) (hi : n≤8) (T : Tri n) :
    s n T 3 * s n T 5 ≤ (s n T 4)^2 ∧ (7≤n → s n T 3 * s n T 5 < (s n T 4)^2) := by
  rcases (show n≤6 ∨ n=7 ∨ n=8 by omega) with sm|rfl|rfl
  · exact ⟨fourth_small_weak hn sm T,fun large=>(by omega : False).elim⟩
  · exact ⟨(fourth_seven_strict T).le,fun _=> fourth_seven_strict T⟩
  · have h:=Octagon.fourth_margin T
    exact ⟨by omega,fun _=>by omega⟩

end PolygonShell
#print axioms PolygonShell.Octagon.fourth_margin
#print axioms PolygonShell.Octagon.fourth_margin_attained
#print axioms PolygonShell.fourth_small_polygons
