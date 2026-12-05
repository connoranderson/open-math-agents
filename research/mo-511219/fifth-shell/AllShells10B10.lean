import AllShells10Defs
open Finset OMA.S_mo_511219 PolygonShell.FiniteCheck
namespace PolygonShell.Finite10
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
theorem rowStrict_80 : strictRow 80 := by decide +kernel
theorem rowStrict_81 : strictRow 81 := by decide +kernel

end PolygonShell.Finite10
