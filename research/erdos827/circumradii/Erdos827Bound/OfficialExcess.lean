import Erdos827Bound.Excess37
import Erdos827Bound.WedgeQuantitative
import SixtyFull

/-! The exact excess of common circumradii used by the two 37-point project reductions. -/
open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii

namespace ErdosThirtySeven
noncomputable def excess (X : Finset Plane) : ℕ :=
  ∑ a∈X, ∑ T∈(X.powersetCard 3).filter (a∈·),
    (((X.powersetCard 3).filter (fun U => a∈U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card-12)

theorem excess_eq_fan {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane)) :
    excess X = Erdos827Bound.apexExcess rad X := by
  classical
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro T hT
  have ht := mem_powersetCard.mp (mem_filter.mp hT).1
  apply congrArg (·-12)
  apply congrArg Finset.card
  apply filter_congr
  intro U hU
  have hu := mem_powersetCard.mp hU
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨r,tr,ur⟩
    exact (rad_agrees gp ht.1 ht.2 tr).trans (rad_agrees gp hu.1 hu.2 ur).symm
  · intro e
    exact ⟨rad T,on_rad gp ht.1 ht.2,e ▸ on_rad gp hu.1 hu.2⟩

/-- The low-excess branch, given the improved geometric apex bound on a bad configuration. -/
theorem low_excess_of_cap {X : Finset Plane} (hX : X.card=37) (gp : InGeneralPosition (X : Set Plane))
    (ex : excess X≤31968)
    (cap16 : (¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) →
      ∀ Q ∈ X.powersetCard 4,(X.filter (cycleApex rad Q)).card≤16) :
    ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  by_contra bad
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have wedge := aggregate_wedge_bound_cap 16 geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun Y hY => quintet_local (mem_powersetCard.mp hY).2 (by
      intro P hP h₂ r
      exact (card_le_card (filter_subset_filter _ (Finset.sdiff_subset_sdiff_left P (mem_powersetCard.mp hY).1))).trans
        (geom P (hP.trans (mem_powersetCard.mp hY).1) h₂ r)))
    (cap16 bad)
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)
  rw [excess_eq_fan gp] at ex
  obtain ⟨Y,hY,h5,col⟩ := Erdos827Bound.low_excess37 geom hX ex wedge
  apply bad ⟨Y,hY,h5,?_⟩
  intro T ht U hu ht3 hu3 ne r tc uc
  exact ne (col T ht U hu ht3 hu3 ((rad_agrees gp (ht.trans hY) ht3 tc).trans
    (rad_agrees gp (hu.trans hY) hu3 uc).symm))

end ErdosThirtySeven
