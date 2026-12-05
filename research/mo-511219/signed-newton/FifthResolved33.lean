import FifthAdmissible33
import NewtonSignedSixth
open OMA.S_mo_511219
namespace PolygonShell.FifthBernstein33

theorem fifth_from_33 {n} (hn:3≤n) (T:Tri n) (large:33≤T.val.card) : s n T 4*s n T 6<s n T 5^2 := by
  exact fifth_from_33_of_six hn T large (NewtonFootprints.native_sixth_signed hn T (by omega))

end PolygonShell.FifthBernstein33
#print axioms PolygonShell.FifthBernstein33.fifth_from_33
