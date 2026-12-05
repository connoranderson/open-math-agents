import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_0 : ∀j:Fin 429,maskOK 0 j := by decide
theorem count_0 : ∀m:Fin 64,countOK 0 m := by decide
theorem class_0 : classOK 0 := by decide
end PolygonShell.NonagonSix
