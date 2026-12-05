import GPEightR23

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem eight_dichotomy (x : Fin 8 → ℝ) (hp : ∀i,0<x i) (ord : StrictMono x) :
    (∃ f : Fin 5 → Fin 8, Function.Injective f ∧ FiveGood (x ∘ f)) ∨ Exceptional x := by
  by_cases bad : ¬ ∃ f : Fin 5 → Fin 8, Function.Injective f ∧ FiveGood (x ∘ f)
  · right
    by_contra no
    exact c126987 ⟨x,hp,ord,no,bad⟩
  · exact Or.inl (Classical.not_not.mp bad)


end RectangularCircumradii.Signed.GPEight
