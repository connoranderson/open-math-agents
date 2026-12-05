import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_4 : ∀j:Fin 429,maskOK 4 j := by decide
theorem count_4 : ∀m:Fin 64,countOK 4 m := by decide
theorem class_4 : classOK 4 := by decide
end PolygonShell.NonagonSix
