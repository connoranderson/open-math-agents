import SixteenGeometry
import EightCounterRepeat

/-! The exact obstruction of sixteen points on the normalized rectangular hyperbola. -/
open Erdos827 EuclideanGeometry
namespace RectangularCircumradii.CounterEight

theorem sixteen_witness : ∃ T : Finset ℝ, T.card=16 ∧ (∀ t∈T,t≠0) ∧
    ∀ Y⊆T.image point,Y.card=5 → ¬ HasDistinctCircumradii Y :=
  sixteen_witness_of repeat_triple

theorem no_unrestricted_eight : ∃ x : Fin 8 → ℝ, (∀ i,0<x i) ∧ StrictMono x ∧
    ∀ g : Fin 5 → Fin 8, ¬ FiveGood (x ∘ g) := ⟨x,x_positive,proper.2,no_good⟩

end RectangularCircumradii.CounterEight
