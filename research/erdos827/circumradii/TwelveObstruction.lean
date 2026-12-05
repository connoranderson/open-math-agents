import PaschExample
import PaschLower

/-! Twelve points in general position on the rectangular hyperbola obstruct every rainbow five. -/
open Erdos827 EuclideanGeometry RectangularCircumradii
namespace HyperbolaPasch

theorem twelve_point_obstruction : ∃ X : Finset Plane, X.card=12 ∧
    InGeneralPosition (X : Set Plane) ∧
    ∀ Y⊆X, Y.card=5 → ¬HasDistinctCircumradii Y := by
  obtain ⟨x,pos,inj,no,e1,e2,e3⟩ := six_parameters
  exact ⟨Pasch12.points x,Pasch12.cardinal x pos inj,
    Pasch12.general x pos (fun a b c d _ _ _ _ _ => no a b c d),
    fun _ => Pasch12.bad x pos e1 e2 e3 _⟩

theorem thirteen_le_n_five : 13 ≤ Erdos827.n 5 := by
  obtain ⟨x,pos,inj,no,e1,e2,e3⟩ := six_parameters
  exact Pasch12.lower x pos inj (fun a b c d _ _ _ _ _ => no a b c d) e1 e2 e3

end HyperbolaPasch
