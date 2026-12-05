import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_22 : ∀j:Fin 429,maskOK 22 j := by decide
theorem count_22 : ∀m:Fin 64,countOK 22 m := by decide
theorem class_22 : classOK 22 := by decide
end PolygonShell.NonagonSix
