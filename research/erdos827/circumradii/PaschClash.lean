import PaschTags

/-! Verification of the six-label Pasch pattern. -/
namespace RectangularCircumradii.Pasch12

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem clash00 (c d e : Fin 6) : ¬ (tags 0 0 c d e).Nodup := by decide +revert

private theorem clash01 (c d e : Fin 6) : ¬ (tags 0 1 c d e).Nodup := by decide +revert

private theorem clash02 (c d e : Fin 6) : ¬ (tags 0 2 c d e).Nodup := by decide +revert

private theorem clash03 (c d e : Fin 6) : ¬ (tags 0 3 c d e).Nodup := by decide +revert

private theorem clash04 (c d e : Fin 6) : ¬ (tags 0 4 c d e).Nodup := by decide +revert

private theorem clash05 (c d e : Fin 6) : ¬ (tags 0 5 c d e).Nodup := by decide +revert

private theorem clash10 (c d e : Fin 6) : ¬ (tags 1 0 c d e).Nodup := by decide +revert

private theorem clash11 (c d e : Fin 6) : ¬ (tags 1 1 c d e).Nodup := by decide +revert

private theorem clash12 (c d e : Fin 6) : ¬ (tags 1 2 c d e).Nodup := by decide +revert

private theorem clash13 (c d e : Fin 6) : ¬ (tags 1 3 c d e).Nodup := by decide +revert

private theorem clash14 (c d e : Fin 6) : ¬ (tags 1 4 c d e).Nodup := by decide +revert

private theorem clash15 (c d e : Fin 6) : ¬ (tags 1 5 c d e).Nodup := by decide +revert

private theorem clash20 (c d e : Fin 6) : ¬ (tags 2 0 c d e).Nodup := by decide +revert

private theorem clash21 (c d e : Fin 6) : ¬ (tags 2 1 c d e).Nodup := by decide +revert

private theorem clash22 (c d e : Fin 6) : ¬ (tags 2 2 c d e).Nodup := by decide +revert

private theorem clash23 (c d e : Fin 6) : ¬ (tags 2 3 c d e).Nodup := by decide +revert

private theorem clash24 (c d e : Fin 6) : ¬ (tags 2 4 c d e).Nodup := by decide +revert

private theorem clash25 (c d e : Fin 6) : ¬ (tags 2 5 c d e).Nodup := by decide +revert

private theorem clash30 (c d e : Fin 6) : ¬ (tags 3 0 c d e).Nodup := by decide +revert

private theorem clash31 (c d e : Fin 6) : ¬ (tags 3 1 c d e).Nodup := by decide +revert

private theorem clash32 (c d e : Fin 6) : ¬ (tags 3 2 c d e).Nodup := by decide +revert

private theorem clash33 (c d e : Fin 6) : ¬ (tags 3 3 c d e).Nodup := by decide +revert

private theorem clash34 (c d e : Fin 6) : ¬ (tags 3 4 c d e).Nodup := by decide +revert

private theorem clash35 (c d e : Fin 6) : ¬ (tags 3 5 c d e).Nodup := by decide +revert

private theorem clash40 (c d e : Fin 6) : ¬ (tags 4 0 c d e).Nodup := by decide +revert

private theorem clash41 (c d e : Fin 6) : ¬ (tags 4 1 c d e).Nodup := by decide +revert

private theorem clash42 (c d e : Fin 6) : ¬ (tags 4 2 c d e).Nodup := by decide +revert

private theorem clash43 (c d e : Fin 6) : ¬ (tags 4 3 c d e).Nodup := by decide +revert

private theorem clash44 (c d e : Fin 6) : ¬ (tags 4 4 c d e).Nodup := by decide +revert

private theorem clash45 (c d e : Fin 6) : ¬ (tags 4 5 c d e).Nodup := by decide +revert

private theorem clash50 (c d e : Fin 6) : ¬ (tags 5 0 c d e).Nodup := by decide +revert

private theorem clash51 (c d e : Fin 6) : ¬ (tags 5 1 c d e).Nodup := by decide +revert

private theorem clash52 (c d e : Fin 6) : ¬ (tags 5 2 c d e).Nodup := by decide +revert

private theorem clash53 (c d e : Fin 6) : ¬ (tags 5 3 c d e).Nodup := by decide +revert

private theorem clash54 (c d e : Fin 6) : ¬ (tags 5 4 c d e).Nodup := by decide +revert

private theorem clash55 (c d e : Fin 6) : ¬ (tags 5 5 c d e).Nodup := by decide +revert

theorem clash (a b c d e : Fin 6) : ¬ (tags a b c d e).Nodup := by
  fin_cases a <;> fin_cases b
  · exact clash00 c d e
  · exact clash01 c d e
  · exact clash02 c d e
  · exact clash03 c d e
  · exact clash04 c d e
  · exact clash05 c d e
  · exact clash10 c d e
  · exact clash11 c d e
  · exact clash12 c d e
  · exact clash13 c d e
  · exact clash14 c d e
  · exact clash15 c d e
  · exact clash20 c d e
  · exact clash21 c d e
  · exact clash22 c d e
  · exact clash23 c d e
  · exact clash24 c d e
  · exact clash25 c d e
  · exact clash30 c d e
  · exact clash31 c d e
  · exact clash32 c d e
  · exact clash33 c d e
  · exact clash34 c d e
  · exact clash35 c d e
  · exact clash40 c d e
  · exact clash41 c d e
  · exact clash42 c d e
  · exact clash43 c d e
  · exact clash44 c d e
  · exact clash45 c d e
  · exact clash50 c d e
  · exact clash51 c d e
  · exact clash52 c d e
  · exact clash53 c d e
  · exact clash54 c d e
  · exact clash55 c d e

end RectangularCircumradii.Pasch12
