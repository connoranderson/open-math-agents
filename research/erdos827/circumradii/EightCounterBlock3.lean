import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash30 (c d e : Fin 8) : ¬ (tags 3 0 c d e).Nodup := by decide +revert

theorem clash31 (c d e : Fin 8) : ¬ (tags 3 1 c d e).Nodup := by decide +revert

theorem clash32 (c d e : Fin 8) : ¬ (tags 3 2 c d e).Nodup := by decide +revert

theorem clash33 (c d e : Fin 8) : ¬ (tags 3 3 c d e).Nodup := by decide +revert

theorem clash34 (c d e : Fin 8) : ¬ (tags 3 4 c d e).Nodup := by decide +revert

theorem clash35 (c d e : Fin 8) : ¬ (tags 3 5 c d e).Nodup := by decide +revert

theorem clash36 (c d e : Fin 8) : ¬ (tags 3 6 c d e).Nodup := by decide +revert

theorem clash37 (c d e : Fin 8) : ¬ (tags 3 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
