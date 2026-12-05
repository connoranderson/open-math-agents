import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j6_0 : joins 6 0 := by decide +kernel
private theorem j6_1 : joins 6 1 := by decide +kernel
private theorem j6_2 : joins 6 2 := by decide +kernel
private theorem j6_3 : joins 6 3 := by decide +kernel
private theorem j6_4 : joins 6 4 := by decide +kernel
private theorem j6_5 : joins 6 5 := by decide +kernel
theorem step6 (i : ℕ) (hi : i≤5) : joins 6 i := by
  interval_cases i
  · exact j6_0
  · exact j6_1
  · exact j6_2
  · exact j6_3
  · exact j6_4
  · exact j6_5
end AssocFourth.ShapeTable
