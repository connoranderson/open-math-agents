import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j7_0 : joins 7 0 := by decide +kernel
private theorem j7_1 : joins 7 1 := by decide +kernel
private theorem j7_2 : joins 7 2 := by decide +kernel
private theorem j7_3 : joins 7 3 := by decide +kernel
private theorem j7_4 : joins 7 4 := by decide +kernel
private theorem j7_5 : joins 7 5 := by decide +kernel
private theorem j7_6 : joins 7 6 := by decide +kernel
theorem step7 (i : ℕ) (hi : i≤6) : joins 7 i := by
  interval_cases i
  · exact j7_0
  · exact j7_1
  · exact j7_2
  · exact j7_3
  · exact j7_4
  · exact j7_5
  · exact j7_6
end AssocFourth.ShapeTable
