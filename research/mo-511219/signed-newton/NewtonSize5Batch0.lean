import NewtonChart
import NewtonSize5Data
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize5Cert
open PolygonShell.NewtonFootprints PolygonShell.NewtonSize5
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem test0 : ∀j:Fin 5, |chartCount row D (Fin.ofNat 5 (0+j.val))|≤2 := by decide
end PolygonShell.NewtonSize5Cert
