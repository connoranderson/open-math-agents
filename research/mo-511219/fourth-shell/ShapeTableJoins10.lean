import ShapeTableData
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem j10_0 : joins 10 0 := by decide +kernel
private theorem j10_1 : joins 10 1 := by decide +kernel
private theorem j10_2 : joins 10 2 := by decide +kernel
private theorem j10_3 : joins 10 3 := by decide +kernel
private theorem j10_4 : joins 10 4 := by decide +kernel
private theorem j10_5 : joins 10 5 := by decide +kernel
private theorem j10_6 : joins 10 6 := by decide +kernel
private theorem j10_7 : joins 10 7 := by decide +kernel
private theorem j10_8 : joins 10 8 := by decide +kernel
private theorem j10_9 : joins 10 9 := by decide +kernel
theorem step10 (i : ℕ) (hi : i≤9) : joins 10 i := by
  interval_cases i
  · exact j10_0
  · exact j10_1
  · exact j10_2
  · exact j10_3
  · exact j10_4
  · exact j10_5
  · exact j10_6
  · exact j10_7
  · exact j10_8
  · exact j10_9
end AssocFourth.ShapeTable
