import FourModel

/-! The seven-direction obstruction implies the sharp four-point thresholds
in both the original and the extended-circumradius formulations. -/
open scoped Classical
open Erdos827 ErdosFourDirections

namespace SevenDirections

theorem no_weak_seven_of_no_model
    (excluded : Model (Additive ℂˣ) → False) : WeakSevenPoints → False :=
  fun points => excluded (ofPoints points)

theorem four_infinite_radius_isLeast
    (excluded : Model (Additive ℂˣ) → False) :
    IsLeast {n | ErdosFourDirections.WeakGood n} 7 :=
  weak_seven_isLeast (no_weak_seven_of_no_model excluded)

theorem four_native_eq_seven
    (excluded : Model (Additive ℂˣ) → False) : Erdos827.n 4 = 7 := by
  apply le_antisymm _ Six.seven_le_n_four
  apply Erdos827.n_le
  intro X size gp
  exact weak_upper_of_no_seven (no_weak_seven_of_no_model excluded) X size
    (noFourCollinear_of_gp gp) gp.2

end SevenDirections

#print axioms SevenDirections.four_native_eq_seven
#print axioms SevenDirections.four_infinite_radius_isLeast
