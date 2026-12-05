import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash60 (c d e : Fin 8) : ¬ (tags 6 0 c d e).Nodup := by decide +revert

theorem clash61 (c d e : Fin 8) : ¬ (tags 6 1 c d e).Nodup := by decide +revert

theorem clash62 (c d e : Fin 8) : ¬ (tags 6 2 c d e).Nodup := by decide +revert

theorem clash63 (c d e : Fin 8) : ¬ (tags 6 3 c d e).Nodup := by decide +revert

theorem clash64 (c d e : Fin 8) : ¬ (tags 6 4 c d e).Nodup := by decide +revert

theorem clash65 (c d e : Fin 8) : ¬ (tags 6 5 c d e).Nodup := by decide +revert

theorem clash66 (c d e : Fin 8) : ¬ (tags 6 6 c d e).Nodup := by decide +revert

theorem clash67 (c d e : Fin 8) : ¬ (tags 6 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
