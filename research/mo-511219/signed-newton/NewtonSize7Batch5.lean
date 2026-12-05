import NewtonChart
import HeptagonChart
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize7Cert
open PolygonShell.NewtonFootprints PolygonShell.HeptagonChart
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem test5 : ∀j:Fin 7, |chartCount row distance (Fin.ofNat 42 (35+j.val))|≤312 := by decide
end PolygonShell.NewtonSize7Cert
