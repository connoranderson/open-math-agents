import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_3 : ∀j:Fin 429,maskOK 3 j := by decide
theorem count_3 : ∀m:Fin 64,countOK 3 m := by decide
theorem class_3 : classOK 3 := by decide
end PolygonShell.NonagonSix
