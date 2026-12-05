import NewtonChart
import HexagonChart
open Finset OMA.S_mo_511219
namespace PolygonShell.NewtonSize6Cert
open PolygonShell.NewtonFootprints PolygonShell.HexagonChart
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem test0 : ∀j:Fin 7, |chartCount row distance (Fin.ofNat 14 (0+j.val))|≤147 := by decide
end PolygonShell.NewtonSize6Cert
