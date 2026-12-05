import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_26 : ∀j:Fin 429,maskOK 26 j := by decide
theorem count_26 : ∀m:Fin 64,countOK 26 m := by decide
theorem class_26 : classOK 26 := by decide
end PolygonShell.NonagonSix
