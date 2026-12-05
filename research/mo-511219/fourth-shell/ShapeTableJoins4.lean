import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j4_0 : joins 4 0 := by decide +kernel
private theorem j4_1 : joins 4 1 := by decide +kernel
private theorem j4_2 : joins 4 2 := by decide +kernel
private theorem j4_3 : joins 4 3 := by decide +kernel
theorem step4 (i : ℕ) (hi : i≤3) : joins 4 i := by
  interval_cases i
  · exact j4_0
  · exact j4_1
  · exact j4_2
  · exact j4_3
end AssocFourth.ShapeTable
