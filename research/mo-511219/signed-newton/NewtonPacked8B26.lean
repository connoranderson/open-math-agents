import NewtonPacked8
namespace PolygonShell.NewtonPacked8
set_option maxRecDepth 50000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 15000000
theorem checked26 : ∀j:Fin 4,cert (Fin.ofNat 132 (104+j.val)) := by decide
end PolygonShell.NewtonPacked8
