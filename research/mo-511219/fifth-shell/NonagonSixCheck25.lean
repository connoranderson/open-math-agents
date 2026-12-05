import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_25 : ∀j:Fin 429,maskOK 25 j := by decide
theorem count_25 : ∀m:Fin 64,countOK 25 m := by decide
theorem class_25 : classOK 25 := by decide
end PolygonShell.NonagonSix
