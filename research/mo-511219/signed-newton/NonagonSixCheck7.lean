import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_7 : ∀j:Fin 429,maskOK 7 j := by decide
theorem count_7 : ∀m:Fin 64,countOK 7 m := by decide
theorem class_7 : classOK 7 := by decide
end PolygonShell.NonagonSix
