import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_11 : ∀j:Fin 429,maskOK 11 j := by decide
theorem count_11 : ∀m:Fin 64,countOK 11 m := by decide
theorem class_11 : classOK 11 := by decide
end PolygonShell.NonagonSix
