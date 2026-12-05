import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_15 : ∀j:Fin 429,maskOK 15 j := by decide
theorem count_15 : ∀m:Fin 64,countOK 15 m := by decide
theorem class_15 : classOK 15 := by decide
end PolygonShell.NonagonSix
