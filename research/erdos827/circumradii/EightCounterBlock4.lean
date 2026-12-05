import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash40 (c d e : Fin 8) : ¬ (tags 4 0 c d e).Nodup := by decide +revert

theorem clash41 (c d e : Fin 8) : ¬ (tags 4 1 c d e).Nodup := by decide +revert

theorem clash42 (c d e : Fin 8) : ¬ (tags 4 2 c d e).Nodup := by decide +revert

theorem clash43 (c d e : Fin 8) : ¬ (tags 4 3 c d e).Nodup := by decide +revert

theorem clash44 (c d e : Fin 8) : ¬ (tags 4 4 c d e).Nodup := by decide +revert

theorem clash45 (c d e : Fin 8) : ¬ (tags 4 5 c d e).Nodup := by decide +revert

theorem clash46 (c d e : Fin 8) : ¬ (tags 4 6 c d e).Nodup := by decide +revert

theorem clash47 (c d e : Fin 8) : ¬ (tags 4 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
