import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash70 (c d e : Fin 8) : ¬ (tags 7 0 c d e).Nodup := by decide +revert

theorem clash71 (c d e : Fin 8) : ¬ (tags 7 1 c d e).Nodup := by decide +revert

theorem clash72 (c d e : Fin 8) : ¬ (tags 7 2 c d e).Nodup := by decide +revert

theorem clash73 (c d e : Fin 8) : ¬ (tags 7 3 c d e).Nodup := by decide +revert

theorem clash74 (c d e : Fin 8) : ¬ (tags 7 4 c d e).Nodup := by decide +revert

theorem clash75 (c d e : Fin 8) : ¬ (tags 7 5 c d e).Nodup := by decide +revert

theorem clash76 (c d e : Fin 8) : ¬ (tags 7 6 c d e).Nodup := by decide +revert

theorem clash77 (c d e : Fin 8) : ¬ (tags 7 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
