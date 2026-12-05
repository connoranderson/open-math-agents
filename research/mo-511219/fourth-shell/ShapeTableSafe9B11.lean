import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_88 : codeOK t9_88 := by decide +kernel
theorem good9_89 : codeOK t9_89 := by decide +kernel
theorem good9_90 : codeOK t9_90 := by decide +kernel
theorem good9_91 : codeOK t9_91 := by decide +kernel
theorem good9_92 : codeOK t9_92 := by decide +kernel
theorem good9_93 : codeOK t9_93 := by decide +kernel
theorem good9_94 : codeOK t9_94 := by decide +kernel
theorem good9_95 : codeOK t9_95 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_88 : span (fun t=>codeOK (entry 9 t)) 88 8 := by
  intro i
  fin_cases i
  · exact good9_88
  · exact good9_89
  · exact good9_90
  · exact good9_91
  · exact good9_92
  · exact good9_93
  · exact good9_94
  · exact good9_95
end AssocFourth.ShapeTable
