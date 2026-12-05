import NineR10

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem magnitude_nine (x : Fin 9 → ℝ) (hp : ∀i,0<x i) (ord : StrictMono x) :
    ∃ f : Fin 5 → Fin 9, Function.Injective f ∧ FiveGood (x ∘ f) := by
  by_contra bad
  exact c326454 ⟨x,hp,ord,bad⟩


end RectangularCircumradii.Signed.Nine
