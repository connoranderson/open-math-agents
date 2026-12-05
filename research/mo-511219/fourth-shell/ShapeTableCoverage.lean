import ShapeTableJoins1
import ShapeTableJoins2
import ShapeTableJoins3
import ShapeTableJoins4
import ShapeTableJoins5
import ShapeTableJoins6
import ShapeTableJoins7
import ShapeTableJoins8
import ShapeTableJoins9
import ShapeTableJoins10
open Finset AssocTreeCode AssocFourth.Small
namespace AssocFourth.ShapeTable
theorem coverage (n : ℕ) (small : n≤10) : covers n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact covers_zero
    | succ n =>
      apply covers_succ n (fun i hi=>ih i (by omega) (by omega))
      intro i hi
      have bound : n≤9 := by omega
      interval_cases n
      · exact step1 i hi
      · exact step2 i hi
      · exact step3 i hi
      · exact step4 i hi
      · exact step5 i hi
      · exact step6 i hi
      · exact step7 i hi
      · exact step8 i hi
      · exact step9 i hi
      · exact step10 i hi
end AssocFourth.ShapeTable
