import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j2_0 : joins 2 0 := by decide +kernel
private theorem j2_1 : joins 2 1 := by decide +kernel
theorem step2 (i : ℕ) (hi : i≤1) : joins 2 i := by
  interval_cases i
  · exact j2_0
  · exact j2_1
end AssocFourth.ShapeTable
