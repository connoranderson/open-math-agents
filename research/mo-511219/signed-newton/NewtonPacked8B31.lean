import NewtonPacked8
namespace PolygonShell.NewtonPacked8
set_option maxRecDepth 50000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 15000000
theorem checked31 : ∀j:Fin 4,cert (Fin.ofNat 132 (124+j.val)) := by decide
end PolygonShell.NewtonPacked8
