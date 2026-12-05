import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_20 : ∀j:Fin 429,maskOK 20 j := by decide
theorem count_20 : ∀m:Fin 64,countOK 20 m := by decide
theorem class_20 : classOK 20 := by decide
end PolygonShell.NonagonSix
