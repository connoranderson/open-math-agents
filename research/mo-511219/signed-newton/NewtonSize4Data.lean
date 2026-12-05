import NewtonChart
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonSize4
def rows : Array (Finset (Diag 4)) := #[{(0, 2)},{(1, 3)}]
def row (i:Fin 2) :=rows[i.val]!
def diags : Finset (Diag 4) :={(0, 2),(1, 3)}
theorem legal : ∀d,d∈diags ↔ IsDiag 4 d:=by decide
theorem tested : ∀i,valid diags (row i):=by decide
def catalog : Catalog 4 2 where
  row:=row
  tri:=fun i=>Catalog.from_test legal (tested i)
  separate:=by intro i j;exact (show ∀i j,row i=row j→i=j by decide) i j
  size_eq:=by rw [show Nat.card (Tri 4)=catalan 2 from AssocEnum.triangulation_count 2,catalan_eq_centralBinom_div];decide
def table : Array (Array ℕ) := #[#[0,1],#[1,0]]
def D (i j : Fin 2) :=(table[i.val]!)[j.val]!
theorem dist (i j:Fin 2) : (assoc 4).Reachable (catalog.vertex i) (catalog.vertex j) ∧ (assoc 4).dist (catalog.vertex i) (catalog.vertex j)=D i j :=  catalog.calculate_dist (by decide) D (by decide) (by decide) (by decide) i j
end PolygonShell.NewtonSize4
