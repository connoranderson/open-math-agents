import Mathlib

/-! Exact integer arithmetic in the three quadratic extensions used by the eight-magnitude example. -/
namespace RectangularCircumradii.CounterEight

structure Model where
  Carrier : Type
  plus : Carrier → Carrier → Carrier
  times : Carrier → Carrier → Carrier
  val : Carrier → ℝ
  plus_val : ∀ a b, val (plus a b)=val a+val b
  times_val : ∀ a b, val (times a b)=val a*val b

abbrev integers : Model where
  Carrier := ℤ
  plus := (·+·)
  times := (·*·)
  val := (↑)
  plus_val := Int.cast_add
  times_val := Int.cast_mul

noncomputable abbrev extend (M : Model) (rad : M.Carrier) (s : ℝ) (hs : s^2=M.val rad) : Model where
  Carrier := M.Carrier × M.Carrier
  plus a b := (M.plus a.1 b.1,M.plus a.2 b.2)
  times a b := (M.plus (M.times a.1 b.1) (M.times rad (M.times a.2 b.2)),
    M.plus (M.times a.1 b.2) (M.times a.2 b.1))
  val a := M.val a.1+s*M.val a.2
  plus_val a b := by simp only [M.plus_val];ring
  times_val a b := by
    simp only [M.times_val,M.plus_val]
    linear_combination -(M.val a.2*M.val b.2)*hs

noncomputable abbrev two : Model := extend integers (2:ℤ) (Real.sqrt 2) (by change (Real.sqrt 2)^2=(2:ℝ);norm_num)
noncomputable abbrev five : Model := extend two ((5,0):ℤ×ℤ) (Real.sqrt 5) (by change (Real.sqrt 5)^2=((5:ℤ):ℝ)+Real.sqrt 2*((0:ℤ):ℝ);norm_num)
noncomputable def P : ℝ := Real.sqrt (10+4*Real.sqrt 5)
noncomputable abbrev field : Model := extend five (((10,0),(4,0)):(ℤ×ℤ)×(ℤ×ℤ)) P (by
  change (Real.sqrt (10+4*Real.sqrt 5))^2 = (((10:ℤ):ℝ)+Real.sqrt 2*((0:ℤ):ℝ))+Real.sqrt 5*(((4:ℤ):ℝ)+Real.sqrt 2*((0:ℤ):ℝ))
  rw [Real.sq_sqrt (by positivity)]
  norm_num
  ring)

abbrev K := ((ℤ×ℤ)×(ℤ×ℤ)) × ((ℤ×ℤ)×(ℤ×ℤ))

def coords (a b c d e f g h : ℤ) : K := (((a,b),(c,d)),((e,f),(g,h)))

theorem val_formula (a b c d e f g h : ℤ) :
    field.val (coords a b c d e f g h) =
      (a+b*Real.sqrt 2)+(c+d*Real.sqrt 2)*Real.sqrt 5+
        ((e+f*Real.sqrt 2)+(g+h*Real.sqrt 2)*Real.sqrt 5)*P := by
  change ((a:ℝ)+Real.sqrt 2*b)+Real.sqrt 5*((c:ℝ)+Real.sqrt 2*d)+
    P*(((e:ℝ)+Real.sqrt 2*f)+Real.sqrt 5*((g:ℝ)+Real.sqrt 2*h)) = _
  ring

end RectangularCircumradii.CounterEight
