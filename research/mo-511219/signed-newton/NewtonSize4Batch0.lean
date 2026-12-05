import NewtonChart
import NewtonSize4Data
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize4Cert
open PolygonShell.NewtonFootprints PolygonShell.NewtonSize4
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem test0 : ∀j:Fin 2, |chartCount row D (Fin.ofNat 2 (0+j.val))|≤1 := by decide
end PolygonShell.NewtonSize4Cert
