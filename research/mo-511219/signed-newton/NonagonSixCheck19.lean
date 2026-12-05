import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_19 : ∀j:Fin 429,maskOK 19 j := by decide
theorem count_19 : ∀m:Fin 64,countOK 19 m := by decide
theorem class_19 : classOK 19 := by decide
end PolygonShell.NonagonSix
