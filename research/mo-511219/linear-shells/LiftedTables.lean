import ModelStats
import HexagonShellTable
import HeptagonShellTable
import SmallShellProfiles

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell

theorem connected_three_rows {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=3) (conn : linked T S) :
    let row:ℕ×ℕ×ℕ := (h T S,residual T S 3,residual T S 4)
    row=(2,5,0) ∨ row=(2,4,1) ∨ row=(3,3,1) := by
  obtain ⟨m,U,f,dim,labels,model⟩:=connected_model n hn T S sub conn
  obtain rfl : m=6 := by omega
  rw [←labels,model.h_eq (Subset.rfl),model.residual_eq (Subset.rfl),model.residual_eq (Subset.rfl)]
  exact Hexagon.rows U

theorem connected_four_rows {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=4) (conn : linked T S) :
    let row:ℕ×ℕ×ℕ×ℕ×ℤ := (h T S,residual T S 4,residual T S 5,matching T S,totalCorrection T S)
    row=(3,14,0,1,4) ∨ row=(3,10,4,1,3) ∨ row=(3,8,6,1,2) ∨ row=(4,7,4,1,2) := by
  obtain ⟨m,U,f,dim,labels,model⟩:=connected_model n hn T S sub conn
  obtain rfl : m=7 := by omega
  rw [←labels,model.h_eq (Subset.rfl),model.residual_eq (Subset.rfl),model.residual_eq (Subset.rfl),
    model.matching_eq (Subset.rfl),model.totalCorrection_eq (Subset.rfl)]
  exact Heptagon.rows U

theorem connected_four_supported {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=4) (conn : linked T S) (k : ℕ) (lo : k≠4) (hi : k≠5) :
    residual T S k=0 := by
  obtain ⟨m,U,f,dim,labels,model⟩:=connected_model n hn T S sub conn
  obtain rfl : m=7 := by omega
  rw [←labels,model.residual_eq (Subset.rfl)]
  exact Heptagon.supported U k lo hi

end PolygonShell
#print axioms PolygonShell.connected_three_rows
#print axioms PolygonShell.connected_four_rows
