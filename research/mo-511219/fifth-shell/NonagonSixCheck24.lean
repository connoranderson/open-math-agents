import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_24 : ∀j:Fin 429,maskOK 24 j := by decide
theorem count_24 : ∀m:Fin 64,countOK 24 m := by decide
theorem class_24 : classOK 24 := by decide
end PolygonShell.NonagonSix
