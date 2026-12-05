import Flip9MetricB0
import Flip9MetricB1
import Flip9MetricB2
import Flip9MetricB3
import Flip9Data
open Finset OMA.S_mo_511219 AssocCuts PolygonShell.FiniteCheck
namespace PolygonShell.Finite9
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
theorem all_metricCase : span metricCase 0 27 := (FiniteCheck.join (FiniteCheck.join (FiniteCheck.join (FiniteCheck.join metricCase_0 (FiniteCheck.join metricCase_1 metricCase_2)) (FiniteCheck.join metricCase_3 (FiniteCheck.join metricCase_4 metricCase_5))) (FiniteCheck.join (FiniteCheck.join metricCase_6 (FiniteCheck.join metricCase_7 metricCase_8)) (FiniteCheck.join (FiniteCheck.join metricCase_9 metricCase_10) (FiniteCheck.join metricCase_11 metricCase_12)))) (FiniteCheck.join (FiniteCheck.join (FiniteCheck.join metricCase_13 (FiniteCheck.join metricCase_14 metricCase_15)) (FiniteCheck.join (FiniteCheck.join metricCase_16 metricCase_17) (FiniteCheck.join metricCase_18 metricCase_19))) (FiniteCheck.join (FiniteCheck.join metricCase_20 (FiniteCheck.join metricCase_21 metricCase_22)) (FiniteCheck.join (FiniteCheck.join metricCase_23 metricCase_24) (FiniteCheck.join metricCase_25 metricCase_26)))))

end PolygonShell.Finite9
