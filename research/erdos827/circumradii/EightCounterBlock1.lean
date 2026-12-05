import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash10 (c d e : Fin 8) : ¬ (tags 1 0 c d e).Nodup := by decide +revert

theorem clash11 (c d e : Fin 8) : ¬ (tags 1 1 c d e).Nodup := by decide +revert

theorem clash12 (c d e : Fin 8) : ¬ (tags 1 2 c d e).Nodup := by decide +revert

theorem clash13 (c d e : Fin 8) : ¬ (tags 1 3 c d e).Nodup := by decide +revert

theorem clash14 (c d e : Fin 8) : ¬ (tags 1 4 c d e).Nodup := by decide +revert

theorem clash15 (c d e : Fin 8) : ¬ (tags 1 5 c d e).Nodup := by decide +revert

theorem clash16 (c d e : Fin 8) : ¬ (tags 1 6 c d e).Nodup := by decide +revert

theorem clash17 (c d e : Fin 8) : ¬ (tags 1 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
