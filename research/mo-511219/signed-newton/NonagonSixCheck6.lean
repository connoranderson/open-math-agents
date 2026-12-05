import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_6 : ∀j:Fin 429,maskOK 6 j := by decide
theorem count_6 : ∀m:Fin 64,countOK 6 m := by decide
theorem class_6 : classOK 6 := by decide
end PolygonShell.NonagonSix
