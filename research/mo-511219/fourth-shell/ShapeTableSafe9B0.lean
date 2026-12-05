import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_0 : codeOK t9_0 := by decide +kernel
theorem good9_1 : codeOK t9_1 := by decide +kernel
theorem good9_2 : codeOK t9_2 := by decide +kernel
theorem good9_3 : codeOK t9_3 := by decide +kernel
theorem good9_4 : codeOK t9_4 := by decide +kernel
theorem good9_5 : codeOK t9_5 := by decide +kernel
theorem good9_6 : codeOK t9_6 := by decide +kernel
theorem good9_7 : codeOK t9_7 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_0 : span (fun t=>codeOK (entry 9 t)) 0 8 := by
  intro i
  fin_cases i
  · exact good9_0
  · exact good9_1
  · exact good9_2
  · exact good9_3
  · exact good9_4
  · exact good9_5
  · exact good9_6
  · exact good9_7
end AssocFourth.ShapeTable
