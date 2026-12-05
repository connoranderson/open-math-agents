import Flip9Data
open Finset OMA.S_mo_511219 AssocCuts PolygonShell.FiniteCheck
namespace PolygonShell.Finite9
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
theorem caseRow_384 : span caseRow 384 12 := by decide +kernel
theorem caseRow_396 : span caseRow 396 12 := by decide +kernel
theorem caseRow_408 : span caseRow 408 12 := by decide +kernel
theorem caseRow_420 : span caseRow 420 9 := by decide +kernel

end PolygonShell.Finite9
