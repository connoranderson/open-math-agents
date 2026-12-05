import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_96 : codeOK t9_96 := by decide +kernel
theorem good9_97 : codeOK t9_97 := by decide +kernel
theorem good9_98 : codeOK t9_98 := by decide +kernel
theorem good9_99 : codeOK t9_99 := by decide +kernel
theorem good9_100 : codeOK t9_100 := by decide +kernel
theorem good9_101 : codeOK t9_101 := by decide +kernel
theorem good9_102 : codeOK t9_102 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_96 : span (fun t=>codeOK (entry 9 t)) 96 7 := by
  intro i
  fin_cases i
  · exact good9_96
  · exact good9_97
  · exact good9_98
  · exact good9_99
  · exact good9_100
  · exact good9_101
  · exact good9_102
end AssocFourth.ShapeTable
