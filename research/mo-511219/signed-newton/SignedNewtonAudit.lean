import FifthResolved33

open OMA.S_mo_511219
namespace SignedNewtonAudit

theorem fifth_large {n:ℕ} (hn:36≤n) (T:Tri n) : s n T 4*s n T 6<s n T 5^2 := by
  apply PolygonShell.FifthBernstein33.fifth_from_33 (by omega) T
  rw [AssocEnum.size_tri (by omega : 2≤n) T]
  omega

end SignedNewtonAudit
set_option format.width 200
#print axioms SignedNewtonAudit.fifth_large
#print axioms PolygonShell.NewtonFootprints.native_sixth_signed
#print axioms PolygonShell.NewtonFootprints.signed
#print axioms PolygonShell.NewtonFootprints.moment_rank
#print axioms PolygonShell.NewtonFootprints.contribution_unlinked
#print axioms PolygonShell.ClusterSizes.short_populations
#print axioms PolygonShell.FifthBernstein33.fifth_strict
