import ShapeTableData
import SmallFlipCheck
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem good9_40 : codeOK t9_40 := by decide +kernel
theorem good9_41 : codeOK t9_41 := by decide +kernel
theorem good9_42 : codeOK t9_42 := by decide +kernel
theorem good9_43 : codeOK t9_43 := by decide +kernel
theorem good9_44 : codeOK t9_44 := by decide +kernel
theorem good9_45 : codeOK t9_45 := by decide +kernel
theorem good9_46 : codeOK t9_46 := by decide +kernel
theorem good9_47 : codeOK t9_47 := by decide +kernel
open PolygonShell.FiniteCheck
theorem range9_40 : span (fun t=>codeOK (entry 9 t)) 40 8 := by
  intro i
  fin_cases i
  · exact good9_40
  · exact good9_41
  · exact good9_42
  · exact good9_43
  · exact good9_44
  · exact good9_45
  · exact good9_46
  · exact good9_47
end AssocFourth.ShapeTable
