import NewtonPacked8Transfer
import NewtonPacked8Checked
open OMA.S_mo_511219
namespace PolygonShell.NewtonPacked8
open PolygonShell.NewtonFootprints
theorem cover (T:Tri 8) : |contribution T 5 T.val|≤504 := all_roots all T
end PolygonShell.NewtonPacked8
#print axioms PolygonShell.NewtonPacked8.cover
