import OctagonSixData
namespace PolygonShell.OctagonSix
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
theorem checked_7 : ∀j:Fin 12,cert (Octagon.block 7 j) := by decide
end PolygonShell.OctagonSix
