import SixtyTransfer
import WedgeAggregate
import QuartetLocal
import Erdos827Bound.QuintetLocal

/-! Sixty points in general position contain a five-point subset with ten distinct circumradii. -/
namespace ErdosSixty
open Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii

theorem rainbow_sixty (X : Finset Plane) (hX : X.card = 60)
    (gp : InGeneralPosition (X : Set Plane)) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  apply geometric_transfer X hX gp
  intro bad
  have hr : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (rad T) :=
    fun _ sub card => on_rad gp sub card
  apply aggregate_wedge_bound (CircumradiusColour.cap gp)
  · exact fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2
  · intro Y hY
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hY
    have capY : Erdos827Bound.PairCap rad Y := by
      intro P hP h₂ r
      apply le_trans _ (CircumradiusColour.cap gp P (hP.trans sub) h₂ r)
      exact card_le_card (filter_subset_filter _ (Finset.sdiff_subset_sdiff_left P sub))
    exact quintet_local card capY
  · exact fun _ hQ => CircumradiusCycles.cycleApex_count gp hr hQ bad
  · exact fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy

theorem n_five_le_sixty : Erdos827.n 5 ≤ 60 :=
  Erdos827.n_le fun X hX gp => rainbow_sixty X hX gp

end ErdosSixty
