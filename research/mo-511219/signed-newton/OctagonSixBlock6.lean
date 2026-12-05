import OctagonSixData
namespace PolygonShell.OctagonSix
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
theorem checked_6 : ∀j:Fin 12,cert (Octagon.block 6 j) := by decide
end PolygonShell.OctagonSix
