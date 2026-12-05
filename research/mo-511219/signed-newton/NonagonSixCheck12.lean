import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_12 : ∀j:Fin 429,maskOK 12 j := by decide
theorem count_12 : ∀m:Fin 64,countOK 12 m := by decide
theorem class_12 : classOK 12 := by decide
end PolygonShell.NonagonSix
