import OctagonSixData
namespace PolygonShell.OctagonSix
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
theorem checked_2 : ∀j:Fin 12,cert (Octagon.block 2 j) := by decide
end PolygonShell.OctagonSix
