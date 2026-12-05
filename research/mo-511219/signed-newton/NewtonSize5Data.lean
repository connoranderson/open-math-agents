import NewtonChart
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonSize5
def rows : Array (Finset (Diag 5)) := #[{(0, 2),(0, 3)},{(0, 3),(1, 3)},{(1, 3),(1, 4)},{(0, 2),(2, 4)},{(1, 4),(2, 4)}]
def row (i:Fin 5) :=rows[i.val]!
def diags : Finset (Diag 5) :={(0, 2),(0, 3),(1, 3),(1, 4),(2, 4)}
theorem legal : ∀d,d∈diags ↔ IsDiag 5 d:=by decide
theorem tested : ∀i,valid diags (row i):=by decide
def catalog : Catalog 5 5 where
  row:=row
  tri:=fun i=>Catalog.from_test legal (tested i)
  separate:=by intro i j;exact (show ∀i j,row i=row j→i=j by decide) i j
  size_eq:=by rw [show Nat.card (Tri 5)=catalan 3 from AssocEnum.triangulation_count 3,catalan_eq_centralBinom_div];decide
def table : Array (Array ℕ) := #[#[0,1,2,1,2],#[1,0,1,2,2],#[2,1,0,2,1],#[1,2,2,0,1],#[2,2,1,1,0]]
def D (i j : Fin 5) :=(table[i.val]!)[j.val]!
theorem dist (i j:Fin 5) : (assoc 5).Reachable (catalog.vertex i) (catalog.vertex j) ∧ (assoc 5).dist (catalog.vertex i) (catalog.vertex j)=D i j :=  catalog.calculate_dist (by decide) D (by decide) (by decide) (by decide) i j
end PolygonShell.NewtonSize5
