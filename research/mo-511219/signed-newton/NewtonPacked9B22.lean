import NewtonPacked9
namespace PolygonShell.NewtonPacked9
set_option maxRecDepth 50000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 15000000
theorem checked22 : ∀j:Fin 1,cert (Fin.ofNat 27 (22+j.val)) := by decide
end PolygonShell.NewtonPacked9
