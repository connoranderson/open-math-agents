import OctagonMetricBlock0
import OctagonMetricBlock1
import OctagonMetricBlock2
import OctagonMetricBlock3
import OctagonMetricBlock4
import OctagonMetricBlock5
import OctagonMetricBlock6
import OctagonMetricBlock7
import OctagonMetricBlock8
import OctagonMetricBlock9
import OctagonMetricBlock10
open Finset
namespace PolygonShell.Octagon
set_option maxRecDepth 30000 in
private theorem checked (i : Fin 132) : metricTest i := by
  apply cover metricTest _ i
  intro t
  fin_cases t
  · exact metricBlock0
  · exact metricBlock1
  · exact metricBlock2
  · exact metricBlock3
  · exact metricBlock4
  · exact metricBlock5
  · exact metricBlock6
  · exact metricBlock7
  · exact metricBlock8
  · exact metricBlock9
  · exact metricBlock10

set_option maxRecDepth 30000 in
theorem metric_cert_all (i : Fin 132) : dist i i=0 ∧
    (∀j:Fin 132,∀v∈neighbors j,dist i v≤dist i j+1) ∧
    (∀j:Fin 132,i≠j → ∃v∈neighbors j,dist i v<dist i j) := by
  obtain ⟨zero,tests⟩:=checked i
  refine ⟨zero,?_,?_⟩
  · intro j v hv
    by_contra! large
    have pos:=card_pos.mpr (show ((neighbors j).filter (fun z=>dist i j+1<dist i z)).Nonempty from
      ⟨v,mem_filter.mpr ⟨hv,large⟩⟩)
    exact (Nat.ne_of_gt pos) (tests j).1
  · intro j ne
    obtain ⟨v,hv⟩:=card_pos.mp ((tests j).2.resolve_left ne)
    exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
end PolygonShell.Octagon
#print axioms PolygonShell.Octagon.metric_cert_all
