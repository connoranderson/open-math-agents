import NewtonSize7Batch0
import NewtonSize7Batch1
import NewtonSize7Batch2
import NewtonSize7Batch3
import NewtonSize7Batch4
import NewtonSize7Batch5
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize7Cert
open PolygonShell.NewtonFootprints PolygonShell.HeptagonChart
set_option maxRecDepth 40000
theorem cover (T:Tri 7) : |contribution T 5 T.val|≤312 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change |contribution (catalog.vertex i) 5 (catalog.row i)|≤312
  rw [count_chart catalog distance chart.verified i]
  change |chartCount row distance i|≤312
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
  · exact test2 0
  · exact test2 1
  · exact test2 2
  · exact test2 3
  · exact test2 4
  · exact test2 5
  · exact test2 6
  · exact test3 0
  · exact test3 1
  · exact test3 2
  · exact test3 3
  · exact test3 4
  · exact test3 5
  · exact test3 6
  · exact test4 0
  · exact test4 1
  · exact test4 2
  · exact test4 3
  · exact test4 4
  · exact test4 5
  · exact test4 6
  · exact test5 0
  · exact test5 1
  · exact test5 2
  · exact test5 3
  · exact test5 4
  · exact test5 5
  · exact test5 6
end PolygonShell.NewtonSize7Cert
#print axioms PolygonShell.NewtonSize7Cert.cover
