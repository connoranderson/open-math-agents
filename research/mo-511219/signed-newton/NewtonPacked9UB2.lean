import NewtonPacked9Upper
namespace PolygonShell.NewtonPacked9
set_option exponentiation.threshold 5000
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
theorem upTest2:∀j:Fin 9,upOK (Fin.ofNat 27 (18+j.val)):=by decide
end PolygonShell.NewtonPacked9
