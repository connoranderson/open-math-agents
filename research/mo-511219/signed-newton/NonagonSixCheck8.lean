import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_8 : ∀j:Fin 429,maskOK 8 j := by decide
theorem count_8 : ∀m:Fin 64,countOK 8 m := by decide
theorem class_8 : classOK 8 := by decide
end PolygonShell.NonagonSix
