import NewtonPacked8Upper
namespace PolygonShell.NewtonPacked8
set_option exponentiation.threshold 5000
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
theorem upTest10:∀j:Fin 12,upOK (Fin.ofNat 132 (120+j.val)):=by decide
end PolygonShell.NewtonPacked8
