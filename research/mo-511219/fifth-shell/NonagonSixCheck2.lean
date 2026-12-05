import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_2 : ∀j:Fin 429,maskOK 2 j := by decide
theorem count_2 : ∀m:Fin 64,countOK 2 m := by decide
theorem class_2 : classOK 2 := by decide
end PolygonShell.NonagonSix
