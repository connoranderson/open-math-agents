import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_18 : ∀j:Fin 429,maskOK 18 j := by decide
theorem count_18 : ∀m:Fin 64,countOK 18 m := by decide
theorem class_18 : classOK 18 := by decide
end PolygonShell.NonagonSix
