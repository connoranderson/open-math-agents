import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_14 : ∀j:Fin 429,maskOK 14 j := by decide
theorem count_14 : ∀m:Fin 64,countOK 14 m := by decide
theorem class_14 : classOK 14 := by decide
end PolygonShell.NonagonSix
