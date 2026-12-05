import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j5_0 : joins 5 0 := by decide +kernel
private theorem j5_1 : joins 5 1 := by decide +kernel
private theorem j5_2 : joins 5 2 := by decide +kernel
private theorem j5_3 : joins 5 3 := by decide +kernel
private theorem j5_4 : joins 5 4 := by decide +kernel
theorem step5 (i : ℕ) (hi : i≤4) : joins 5 i := by
  interval_cases i
  · exact j5_0
  · exact j5_1
  · exact j5_2
  · exact j5_3
  · exact j5_4
end AssocFourth.ShapeTable
