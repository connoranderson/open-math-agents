import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash50 (c d e : Fin 8) : ¬ (tags 5 0 c d e).Nodup := by decide +revert

theorem clash51 (c d e : Fin 8) : ¬ (tags 5 1 c d e).Nodup := by decide +revert

theorem clash52 (c d e : Fin 8) : ¬ (tags 5 2 c d e).Nodup := by decide +revert

theorem clash53 (c d e : Fin 8) : ¬ (tags 5 3 c d e).Nodup := by decide +revert

theorem clash54 (c d e : Fin 8) : ¬ (tags 5 4 c d e).Nodup := by decide +revert

theorem clash55 (c d e : Fin 8) : ¬ (tags 5 5 c d e).Nodup := by decide +revert

theorem clash56 (c d e : Fin 8) : ¬ (tags 5 6 c d e).Nodup := by decide +revert

theorem clash57 (c d e : Fin 8) : ¬ (tags 5 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
