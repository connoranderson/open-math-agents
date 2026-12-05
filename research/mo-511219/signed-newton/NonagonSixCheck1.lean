import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_1 : ∀j:Fin 429,maskOK 1 j := by decide
theorem count_1 : ∀m:Fin 64,countOK 1 m := by decide
theorem class_1 : classOK 1 := by decide
end PolygonShell.NonagonSix
