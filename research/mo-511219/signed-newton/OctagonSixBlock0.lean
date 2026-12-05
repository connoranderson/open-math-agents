import OctagonSixData
namespace PolygonShell.OctagonSix
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
theorem checked_0 : ∀j:Fin 12,cert (Octagon.block 0 j) := by decide
end PolygonShell.OctagonSix
