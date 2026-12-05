import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_72 : codeOK t9_72 := by decide +kernel
theorem good9_73 : codeOK t9_73 := by decide +kernel
theorem good9_74 : codeOK t9_74 := by decide +kernel
theorem good9_75 : codeOK t9_75 := by decide +kernel
theorem good9_76 : codeOK t9_76 := by decide +kernel
theorem good9_77 : codeOK t9_77 := by decide +kernel
theorem good9_78 : codeOK t9_78 := by decide +kernel
theorem good9_79 : codeOK t9_79 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_72 : span (fun t=>codeOK (entry 9 t)) 72 8 := by
  intro i
  fin_cases i
  · exact good9_72
  · exact good9_73
  · exact good9_74
  · exact good9_75
  · exact good9_76
  · exact good9_77
  · exact good9_78
  · exact good9_79
end AssocFourth.ShapeTable
