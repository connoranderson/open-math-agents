import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_21 : ∀j:Fin 429,maskOK 21 j := by decide
theorem count_21 : ∀m:Fin 64,countOK 21 m := by decide
theorem class_21 : classOK 21 := by decide
end PolygonShell.NonagonSix
