import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j3_0 : joins 3 0 := by decide +kernel
private theorem j3_1 : joins 3 1 := by decide +kernel
private theorem j3_2 : joins 3 2 := by decide +kernel
theorem step3 (i : ℕ) (hi : i≤2) : joins 3 i := by
  interval_cases i
  · exact j3_0
  · exact j3_1
  · exact j3_2
end AssocFourth.ShapeTable
