import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_48 : codeOK t9_48 := by decide +kernel
theorem good9_49 : codeOK t9_49 := by decide +kernel
theorem good9_50 : codeOK t9_50 := by decide +kernel
theorem good9_51 : codeOK t9_51 := by decide +kernel
theorem good9_52 : codeOK t9_52 := by decide +kernel
theorem good9_53 : codeOK t9_53 := by decide +kernel
theorem good9_54 : codeOK t9_54 := by decide +kernel
theorem good9_55 : codeOK t9_55 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_48 : span (fun t=>codeOK (entry 9 t)) 48 8 := by
  intro i
  fin_cases i
  · exact good9_48
  · exact good9_49
  · exact good9_50
  · exact good9_51
  · exact good9_52
  · exact good9_53
  · exact good9_54
  · exact good9_55
end AssocFourth.ShapeTable
