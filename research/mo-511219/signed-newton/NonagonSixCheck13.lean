import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_13 : ∀j:Fin 429,maskOK 13 j := by decide
theorem count_13 : ∀m:Fin 64,countOK 13 m := by decide
theorem class_13 : classOK 13 := by decide
end PolygonShell.NonagonSix
