import NewtonPacked9Transfer
import NewtonPacked9Checked
open OMA.S_mo_511219
namespace PolygonShell.NewtonPacked9
open PolygonShell.NewtonFootprints
theorem cover (T:Tri 9) : |contribution T 5 T.val|≤252 := all_roots all T
end PolygonShell.NewtonPacked9
#print axioms PolygonShell.NewtonPacked9.cover
