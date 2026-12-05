import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_64 : codeOK t9_64 := by decide +kernel
theorem good9_65 : codeOK t9_65 := by decide +kernel
theorem good9_66 : codeOK t9_66 := by decide +kernel
theorem good9_67 : codeOK t9_67 := by decide +kernel
theorem good9_68 : codeOK t9_68 := by decide +kernel
theorem good9_69 : codeOK t9_69 := by decide +kernel
theorem good9_70 : codeOK t9_70 := by decide +kernel
theorem good9_71 : codeOK t9_71 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_64 : span (fun t=>codeOK (entry 9 t)) 64 8 := by
  intro i
  fin_cases i
  · exact good9_64
  · exact good9_65
  · exact good9_66
  · exact good9_67
  · exact good9_68
  · exact good9_69
  · exact good9_70
  · exact good9_71
end AssocFourth.ShapeTable
