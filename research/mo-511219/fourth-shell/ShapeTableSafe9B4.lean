import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_32 : codeOK t9_32 := by decide +kernel
theorem good9_33 : codeOK t9_33 := by decide +kernel
theorem good9_34 : codeOK t9_34 := by decide +kernel
theorem good9_35 : codeOK t9_35 := by decide +kernel
theorem good9_36 : codeOK t9_36 := by decide +kernel
theorem good9_37 : codeOK t9_37 := by decide +kernel
theorem good9_38 : codeOK t9_38 := by decide +kernel
theorem good9_39 : codeOK t9_39 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_32 : span (fun t=>codeOK (entry 9 t)) 32 8 := by
  intro i
  fin_cases i
  · exact good9_32
  · exact good9_33
  · exact good9_34
  · exact good9_35
  · exact good9_36
  · exact good9_37
  · exact good9_38
  · exact good9_39
end AssocFourth.ShapeTable
