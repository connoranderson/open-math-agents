import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j9_0 : joins 9 0 := by decide +kernel
private theorem j9_1 : joins 9 1 := by decide +kernel
private theorem j9_2 : joins 9 2 := by decide +kernel
private theorem j9_3 : joins 9 3 := by decide +kernel
private theorem j9_4 : joins 9 4 := by decide +kernel
private theorem j9_5 : joins 9 5 := by decide +kernel
private theorem j9_6 : joins 9 6 := by decide +kernel
private theorem j9_7 : joins 9 7 := by decide +kernel
private theorem j9_8 : joins 9 8 := by decide +kernel
theorem step9 (i : ℕ) (hi : i≤8) : joins 9 i := by
  interval_cases i
  · exact j9_0
  · exact j9_1
  · exact j9_2
  · exact j9_3
  · exact j9_4
  · exact j9_5
  · exact j9_6
  · exact j9_7
  · exact j9_8
end AssocFourth.ShapeTable
