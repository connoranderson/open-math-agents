import NewtonSize5Batch0
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize5Cert
open PolygonShell.NewtonFootprints PolygonShell.NewtonSize5
set_option maxRecDepth 40000
theorem cover (T:Tri 5) : |contribution T 5 T.val|≤2 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change |contribution (catalog.vertex i) 5 (catalog.row i)|≤2
  rw [count_chart catalog D dist i]
  change |chartCount row D i|≤2
  fin_cases i
  · exact test0 0
  · exact test0 1
  · exact test0 2
  · exact test0 3
  · exact test0 4
end PolygonShell.NewtonSize5Cert
#print axioms PolygonShell.NewtonSize5Cert.cover
