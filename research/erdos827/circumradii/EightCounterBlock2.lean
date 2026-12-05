import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash20 (c d e : Fin 8) : ¬ (tags 2 0 c d e).Nodup := by decide +revert

theorem clash21 (c d e : Fin 8) : ¬ (tags 2 1 c d e).Nodup := by decide +revert

theorem clash22 (c d e : Fin 8) : ¬ (tags 2 2 c d e).Nodup := by decide +revert

theorem clash23 (c d e : Fin 8) : ¬ (tags 2 3 c d e).Nodup := by decide +revert

theorem clash24 (c d e : Fin 8) : ¬ (tags 2 4 c d e).Nodup := by decide +revert

theorem clash25 (c d e : Fin 8) : ¬ (tags 2 5 c d e).Nodup := by decide +revert

theorem clash26 (c d e : Fin 8) : ¬ (tags 2 6 c d e).Nodup := by decide +revert

theorem clash27 (c d e : Fin 8) : ¬ (tags 2 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
