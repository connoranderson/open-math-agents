import NonagonSixData
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem mask_10 : ∀j:Fin 429,maskOK 10 j := by decide
theorem count_10 : ∀m:Fin 64,countOK 10 m := by decide
theorem class_10 : classOK 10 := by decide
end PolygonShell.NonagonSix
