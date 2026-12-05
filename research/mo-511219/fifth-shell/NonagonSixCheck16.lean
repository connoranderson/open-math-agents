import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_16 : ∀j:Fin 429,maskOK 16 j := by decide
theorem count_16 : ∀m:Fin 64,countOK 16 m := by decide
theorem class_16 : classOK 16 := by decide
end PolygonShell.NonagonSix
