import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_80 : codeOK t9_80 := by decide +kernel
theorem good9_81 : codeOK t9_81 := by decide +kernel
theorem good9_82 : codeOK t9_82 := by decide +kernel
theorem good9_83 : codeOK t9_83 := by decide +kernel
theorem good9_84 : codeOK t9_84 := by decide +kernel
theorem good9_85 : codeOK t9_85 := by decide +kernel
theorem good9_86 : codeOK t9_86 := by decide +kernel
theorem good9_87 : codeOK t9_87 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_80 : span (fun t=>codeOK (entry 9 t)) 80 8 := by
  intro i
  fin_cases i
  · exact good9_80
  · exact good9_81
  · exact good9_82
  · exact good9_83
  · exact good9_84
  · exact good9_85
  · exact good9_86
  · exact good9_87
end AssocFourth.ShapeTable
