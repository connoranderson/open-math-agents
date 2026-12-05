import OctagonMetricTest
namespace PolygonShell.Octagon
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem metricBlock10 : ∀t : Fin 12,metricTest (block 10 t) := by decide +kernel
end PolygonShell.Octagon
