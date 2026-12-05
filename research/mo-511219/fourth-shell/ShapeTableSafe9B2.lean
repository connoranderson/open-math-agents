import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_16 : codeOK t9_16 := by decide +kernel
theorem good9_17 : codeOK t9_17 := by decide +kernel
theorem good9_18 : codeOK t9_18 := by decide +kernel
theorem good9_19 : codeOK t9_19 := by decide +kernel
theorem good9_20 : codeOK t9_20 := by decide +kernel
theorem good9_21 : codeOK t9_21 := by decide +kernel
theorem good9_22 : codeOK t9_22 := by decide +kernel
theorem good9_23 : codeOK t9_23 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_16 : span (fun t=>codeOK (entry 9 t)) 16 8 := by
  intro i
  fin_cases i
  · exact good9_16
  · exact good9_17
  · exact good9_18
  · exact good9_19
  · exact good9_20
  · exact good9_21
  · exact good9_22
  · exact good9_23
end AssocFourth.ShapeTable
