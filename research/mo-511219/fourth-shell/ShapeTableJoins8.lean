import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j8_0 : joins 8 0 := by decide +kernel
private theorem j8_1 : joins 8 1 := by decide +kernel
private theorem j8_2 : joins 8 2 := by decide +kernel
private theorem j8_3 : joins 8 3 := by decide +kernel
private theorem j8_4 : joins 8 4 := by decide +kernel
private theorem j8_5 : joins 8 5 := by decide +kernel
private theorem j8_6 : joins 8 6 := by decide +kernel
private theorem j8_7 : joins 8 7 := by decide +kernel
theorem step8 (i : ℕ) (hi : i≤7) : joins 8 i := by
  interval_cases i
  · exact j8_0
  · exact j8_1
  · exact j8_2
  · exact j8_3
  · exact j8_4
  · exact j8_5
  · exact j8_6
  · exact j8_7
end AssocFourth.ShapeTable
