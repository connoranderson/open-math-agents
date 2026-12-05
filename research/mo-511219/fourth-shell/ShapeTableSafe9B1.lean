import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_8 : codeOK t9_8 := by decide +kernel
theorem good9_9 : codeOK t9_9 := by decide +kernel
theorem good9_10 : codeOK t9_10 := by decide +kernel
theorem good9_11 : codeOK t9_11 := by decide +kernel
theorem good9_12 : codeOK t9_12 := by decide +kernel
theorem good9_13 : codeOK t9_13 := by decide +kernel
theorem good9_14 : codeOK t9_14 := by decide +kernel
theorem good9_15 : codeOK t9_15 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_8 : span (fun t=>codeOK (entry 9 t)) 8 8 := by
  intro i
  fin_cases i
  · exact good9_8
  · exact good9_9
  · exact good9_10
  · exact good9_11
  · exact good9_12
  · exact good9_13
  · exact good9_14
  · exact good9_15
end AssocFourth.ShapeTable
