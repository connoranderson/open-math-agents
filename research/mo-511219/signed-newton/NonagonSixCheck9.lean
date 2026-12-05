import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_9 : ∀j:Fin 429,maskOK 9 j := by decide
theorem count_9 : ∀m:Fin 64,countOK 9 m := by decide
theorem class_9 : classOK 9 := by decide
end PolygonShell.NonagonSix
