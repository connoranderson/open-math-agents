import FifthBell340
import SixthWitnesses
import PolygonShellsThroughTen

open OMA.S_mo_511219
namespace FifthArchiveAudit

theorem fifth_large {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (large : 340 ≤ n-3) :
    s n T 4 * s n T 6 < s n T 5 ^ 2 := by
  apply PolygonShell.FifthBell.fifth_from_340 hn T
  rwa [AssocEnum.size_tri (by omega : 2 ≤ n) T]

end FifthArchiveAudit
set_option format.width 200
#print axioms FifthArchiveAudit.fifth_large
#print axioms PolygonShell.all_shells_through_ten
#print axioms PolygonShell.Sixth.sixth_expansion
#print axioms PolygonShell.NonagonSix.profile_eq
#print axioms PolygonShell.NonagonSix.sextic_sharp
#print axioms PolygonShell.NonagonSix.attained
#print axioms PolygonShell.OctagonSix.profile_eq
#print axioms PolygonShell.OctagonSix.delay_sharp
#print axioms PolygonShell.OctagonSix.attained
#print axioms PolygonShell.FifthBell.fifth_log
