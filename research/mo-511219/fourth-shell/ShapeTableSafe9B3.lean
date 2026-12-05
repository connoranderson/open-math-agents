import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_24 : codeOK t9_24 := by decide +kernel
theorem good9_25 : codeOK t9_25 := by decide +kernel
theorem good9_26 : codeOK t9_26 := by decide +kernel
theorem good9_27 : codeOK t9_27 := by decide +kernel
theorem good9_28 : codeOK t9_28 := by decide +kernel
theorem good9_29 : codeOK t9_29 := by decide +kernel
theorem good9_30 : codeOK t9_30 := by decide +kernel
theorem good9_31 : codeOK t9_31 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_24 : span (fun t=>codeOK (entry 9 t)) 24 8 := by
  intro i
  fin_cases i
  · exact good9_24
  · exact good9_25
  · exact good9_26
  · exact good9_27
  · exact good9_28
  · exact good9_29
  · exact good9_30
  · exact good9_31
end AssocFourth.ShapeTable
