import NewtonSize6Batch0
import NewtonSize6Batch1
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize6Cert
open PolygonShell.NewtonFootprints PolygonShell.HexagonChart
set_option maxRecDepth 40000
theorem cover (T:Tri 6) : |contribution T 5 T.val|≤147 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change |contribution (catalog.vertex i) 5 (catalog.row i)|≤147
  rw [count_chart catalog distance chart.verified i]
  change |chartCount row distance i|≤147
  fin_cases i
  · exact test0 0
  · exact test0 1
  · exact test0 2
  · exact test0 3
  · exact test0 4
  · exact test0 5
  · exact test0 6
  · exact test1 0
  · exact test1 1
  · exact test1 2
  · exact test1 3
  · exact test1 4
  · exact test1 5
  · exact test1 6
end PolygonShell.NewtonSize6Cert
#print axioms PolygonShell.NewtonSize6Cert.cover
