import ShapeTableCoverage
import ShapeTableSafe9B0
import ShapeTableSafe9B1
import ShapeTableSafe9B2
import ShapeTableSafe9B3
import ShapeTableSafe9B4
import ShapeTableSafe9B5
import ShapeTableSafe9B6
import ShapeTableSafe9B7
import ShapeTableSafe9B8
import ShapeTableSafe9B9
import ShapeTableSafe9B10
import ShapeTableSafe9B11
import ShapeTableSafe9B12
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
open PolygonShell.FiniteCheck
theorem rank8 (c : Code) (mem : c∈codes 9) : codeOK c := by
  obtain ⟨i,rfl⟩:=coverage 9 (by decide) c mem
  have h : span (fun t=>codeOK (entry 9 t)) 0 103 := (PolygonShell.FiniteCheck.join range9_0 (PolygonShell.FiniteCheck.join range9_8 (PolygonShell.FiniteCheck.join range9_16 (PolygonShell.FiniteCheck.join range9_24 (PolygonShell.FiniteCheck.join range9_32 (PolygonShell.FiniteCheck.join range9_40 (PolygonShell.FiniteCheck.join range9_48 (PolygonShell.FiniteCheck.join range9_56 (PolygonShell.FiniteCheck.join range9_64 (PolygonShell.FiniteCheck.join range9_72 (PolygonShell.FiniteCheck.join range9_80 (PolygonShell.FiniteCheck.join range9_88 range9_96))))))))))))
  simpa only [Nat.zero_add] using h i
end AssocFourth.ShapeTable
#print axioms AssocFourth.ShapeTable.rank8
