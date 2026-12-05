import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_5 : ∀j:Fin 429,maskOK 5 j := by decide
theorem count_5 : ∀m:Fin 64,countOK 5 m := by decide
theorem class_5 : classOK 5 := by decide
end PolygonShell.NonagonSix
