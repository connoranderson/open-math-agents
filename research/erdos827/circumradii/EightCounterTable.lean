import EightCounterValues
import EightCounterTags

/-! The integer index of a triple evaluates to its true circumradius expression. -/
namespace RectangularCircumradii.CounterEight

def palette : Array K := #[coords 0 (-80) 0 40 (-116) 0 52 0, coords 0 (-80) 0 40 100 0 (-44) 0, coords 0 (-60) 0 (-20) 40 0 0 0, coords 0 (-60) 0 28 (-80) 0 40 0, coords 0 (-20) 0 (-8) 8 0 4 0, coords 0 (-20) 0 12 28 0 (-12) 0, coords 0 (-8) 0 8 0 0 0 0, coords 0 (-4) 0 (-4) 8 0 0 0, coords 0 (-4) 0 4 (-16) 0 8 0, coords 0 0 0 0 (-320) 0 144 0, coords 0 0 0 0 (-16) 0 8 0, coords 0 0 0 0 (-4) 0 4 0, coords 0 0 0 0 0 0 8 0, coords 0 0 0 0 8 0 0 0, coords 0 0 0 0 8 0 8 0, coords 0 0 0 0 24 0 (-8) 0, coords 0 0 0 0 40 0 (-16) 0, coords 0 0 0 0 80 0 32 0, coords 0 0 0 4 (-8) 0 4 0, coords 0 0 0 4 4 0 0 0, coords 0 0 0 8 0 0 0 0, coords 0 0 0 80 0 0 0 0, coords 0 4 0 0 (-8) 0 4 0, coords 0 4 0 0 4 0 0 0, coords 0 4 0 4 (-4) 0 4 0, coords 0 4 0 4 0 0 0 0, coords 0 8 0 0 0 0 0 0, coords 0 12 0 (-4) (-16) 0 8 0, coords 0 12 0 4 8 0 0 0, coords 0 16 0 0 0 0 0 0, coords 0 16 0 8 0 0 0 0, coords 0 20 0 0 (-20) 0 8 0, coords 0 20 0 0 16 0 (-4) 0, coords 0 20 0 4 (-8) 0 8 0, coords 0 20 0 4 4 0 (-4) 0, coords 0 24 0 (-8) 28 0 (-12) 0, coords 0 24 0 12 8 0 4 0, coords 0 40 0 (-16) (-44) 0 20 0, coords 0 40 0 (-16) 28 0 (-12) 0, coords 0 40 0 (-8) 0 0 0 0, coords 0 40 0 16 (-4) 0 (-4) 0, coords 0 40 0 16 0 0 0 0, coords 0 40 0 16 12 0 4 0, coords 0 60 0 (-20) (-80) 0 40 0, coords 0 60 0 28 40 0 0 0, coords 0 80 0 40 (-20) 0 (-12) 0, coords 0 80 0 40 28 0 12 0]

theorem table_values (a b c : Fin 8) : raw a b c=palette[color a b c]! := by
  fin_cases a <;> decide +revert

theorem color_sound (a b c : Fin 8) : F (x a) (x b) (x c)=ev palette[color a b c]! := by
  rw [evaluate,table_values]

end RectangularCircumradii.CounterEight
