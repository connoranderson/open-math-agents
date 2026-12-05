import EightCounterTags

/-! Finite duplicate checks with the first magnitude fixed. -/
namespace RectangularCircumradii.CounterEight

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem clash00 (c d e : Fin 8) : ¬ (tags 0 0 c d e).Nodup := by decide +revert

theorem clash01 (c d e : Fin 8) : ¬ (tags 0 1 c d e).Nodup := by decide +revert

theorem clash02 (c d e : Fin 8) : ¬ (tags 0 2 c d e).Nodup := by decide +revert

theorem clash03 (c d e : Fin 8) : ¬ (tags 0 3 c d e).Nodup := by decide +revert

theorem clash04 (c d e : Fin 8) : ¬ (tags 0 4 c d e).Nodup := by decide +revert

theorem clash05 (c d e : Fin 8) : ¬ (tags 0 5 c d e).Nodup := by decide +revert

theorem clash06 (c d e : Fin 8) : ¬ (tags 0 6 c d e).Nodup := by decide +revert

theorem clash07 (c d e : Fin 8) : ¬ (tags 0 7 c d e).Nodup := by decide +revert

end RectangularCircumradii.CounterEight
