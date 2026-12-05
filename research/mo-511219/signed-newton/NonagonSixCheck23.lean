import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_23 : ∀j:Fin 429,maskOK 23 j := by decide
theorem count_23 : ∀m:Fin 64,countOK 23 m := by decide
theorem class_23 : classOK 23 := by decide
end PolygonShell.NonagonSix
