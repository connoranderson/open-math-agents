import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j1_0 : joins 1 0 := by decide +kernel
theorem step1 (i : ℕ) (hi : i≤0) : joins 1 i := by
  interval_cases i
  · exact j1_0
end AssocFourth.ShapeTable
