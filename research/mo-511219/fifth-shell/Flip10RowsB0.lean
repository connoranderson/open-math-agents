import Flip10Data
open Finset OMA.S_mo_511219 AssocCuts PolygonShell.FiniteCheck
namespace PolygonShell.Finite10
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
theorem caseRow_0 : span caseRow 0 12 := by decide +kernel
theorem caseRow_12 : span caseRow 12 12 := by decide +kernel
theorem caseRow_24 : span caseRow 24 12 := by decide +kernel
theorem caseRow_36 : span caseRow 36 12 := by decide +kernel
theorem caseRow_48 : span caseRow 48 12 := by decide +kernel
theorem caseRow_60 : span caseRow 60 12 := by decide +kernel
theorem caseRow_72 : span caseRow 72 12 := by decide +kernel
theorem caseRow_84 : span caseRow 84 12 := by decide +kernel

end PolygonShell.Finite10
