import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_56 : codeOK t9_56 := by decide +kernel
theorem good9_57 : codeOK t9_57 := by decide +kernel
theorem good9_58 : codeOK t9_58 := by decide +kernel
theorem good9_59 : codeOK t9_59 := by decide +kernel
theorem good9_60 : codeOK t9_60 := by decide +kernel
theorem good9_61 : codeOK t9_61 := by decide +kernel
theorem good9_62 : codeOK t9_62 := by decide +kernel
theorem good9_63 : codeOK t9_63 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_56 : span (fun t=>codeOK (entry 9 t)) 56 8 := by
  intro i
  fin_cases i
  · exact good9_56
  · exact good9_57
  · exact good9_58
  · exact good9_59
  · exact good9_60
  · exact good9_61
  · exact good9_62
  · exact good9_63
end AssocFourth.ShapeTable
