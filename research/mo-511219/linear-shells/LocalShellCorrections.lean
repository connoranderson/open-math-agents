import HexagonShellTable
import HeptagonShellTable

open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell

/-- The remainder after singleton, pair, matching and connected-triple
terms in the four-diagonal residual, as in IsItSolved 2612.00723. -/
noncomputable def quarticCorrection {n : ℕ} (T : Tri n) (R : Finset (Diag n)) : ℤ :=
  (residual T R 4 : ℤ) - 1 - h T R - matching T R - totalCorrection T R

theorem Hexagon.corrections (T : Tri 6) :
    (h T T.val,tripleCorrection T T.val,residual T T.val 4)=(2,2,0) ∨
    (h T T.val,tripleCorrection T T.val,residual T T.val 4)=(2,1,1) ∨
    (h T T.val,tripleCorrection T T.val,residual T T.val 4)=(3,-1,1) := by
  rcases Hexagon.rows T with hr|hr|hr <;>
    simp only [Hexagon.profile,Prod.mk.injEq] at hr <;>
    simp [tripleCorrection,hr.1,hr.2.1,hr.2.2]

theorem Heptagon.corrections (T : Tri 7) :
    (h T T.val,matching T T.val,totalCorrection T T.val,quarticCorrection T T.val)=(3,1,4,5) ∨
    (h T T.val,matching T T.val,totalCorrection T T.val,quarticCorrection T T.val)=(3,1,3,2) ∨
    (h T T.val,matching T T.val,totalCorrection T T.val,quarticCorrection T T.val)=(3,1,2,1) ∨
    (h T T.val,matching T T.val,totalCorrection T T.val,quarticCorrection T T.val)=(4,1,2,-1) := by
  rcases Heptagon.rows T with hr|hr|hr|hr <;>
    simp only [Heptagon.profile,Prod.mk.injEq] at hr <;>
    norm_num [quarticCorrection,hr.1,hr.2.1,hr.2.2.2.1,hr.2.2.2.2]

#print axioms Hexagon.corrections
#print axioms Heptagon.corrections
end PolygonShell
