import FifthExactAssembly
import FourthNativeMedium
import FourthSmallPolygons
import Flip9Complete
import OctagonProfiles
import Flip10Complete
import FourthEquality
import FourthShellAll

open OMA.S_mo_511219
namespace FourthArchiveAudit
theorem fourth {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    s n T 3 * s n T 5 ≤ (s n T 4)^2 ∧ (7 ≤ n → s n T 3 * s n T 5 < (s n T 4)^2) :=
  PolygonShell.fourth_all hn T
end FourthArchiveAudit

set_option format.width 200
#print axioms PolygonShell.Fifth.shell_five_exact
#print axioms PolygonShell.Fifth.fourth_from_fourteen
#print axioms PolygonShell.fourth_small_polygons
#print axioms PolygonShell.Octagon.fourth_margin_attained
#print axioms PolygonShell.Finite9.fourth
#print axioms PolygonShell.Octagon.profile_eq
#print axioms PolygonShell.Octagon.profile_population
#print axioms PolygonShell.Finite10.fourth
#print axioms PolygonShell.hexagon_fan_count
#print axioms PolygonShell.first_four
#print axioms PolygonShell.fourth_equality_iff
#print axioms PolygonShell.fourth_strict_iff_occupied
#print axioms PolygonShell.fourth_all
#print axioms FourthArchiveAudit.fourth
