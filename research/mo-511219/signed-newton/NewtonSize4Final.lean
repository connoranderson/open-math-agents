import NewtonSize4Batch0
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize4Cert
open PolygonShell.NewtonFootprints PolygonShell.NewtonSize4
set_option maxRecDepth 40000
theorem cover (T:Tri 4) : |contribution T 5 T.val|≤1 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change |contribution (catalog.vertex i) 5 (catalog.row i)|≤1
  rw [count_chart catalog D dist i]
  change |chartCount row D i|≤1
  fin_cases i
  · exact test0 0
  · exact test0 1
end PolygonShell.NewtonSize4Cert
#print axioms PolygonShell.NewtonSize4Cert.cover
