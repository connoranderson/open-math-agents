import FourClosed
import FourThresholds

/-! The sharp thresholds under the ordinary and infinite-radius conventions. -/
namespace SevenDirections

theorem n_four_exact : Erdos827.n 4=7 :=
  four_native_eq_seven Certified.excluded

theorem weak_n_four_exact : IsLeast {n | ErdosFourDirections.WeakGood n} 7 :=
  four_infinite_radius_isLeast Certified.excluded

end SevenDirections

#print axioms SevenDirections.n_four_exact
#print axioms SevenDirections.weak_n_four_exact
