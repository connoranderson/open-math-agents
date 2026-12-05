import ApexCap
import CycleOrders
import RadiusAPI

/-! The cap of twenty apices for a fixed quadrilateral in a bad configuration. -/
namespace CircumradiusCycles
open Finset EuclideanGeometry Erdos827 LinkWedges RectangularCircumradii

open Classical in
theorem cycleApex_count {X Q : Finset Plane} {rad : Finset Plane → ℝ}
    (gp : InGeneralPosition (X:Set Plane))
    (hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q∈X.powersetCard 4)
    (bad : ¬ ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y) :
    (X.filter (cycleApex rad Q)).card≤20 := by
  classical
  let A := X.filter (cycleApex rad Q)
  by_cases any : A.Nonempty
  · obtain ⟨b,hb⟩ := any
    obtain ⟨bX,bcy⟩ := mem_filter.mp hb
    obtain ⟨q,r,hq,diag,cr⟩ := cycleApex_geometry gp.2 hr bX hQ bcy
    have qm (i : Fin 4) : q i∈Q := hq ▸ mem_image_of_mem q (mem_univ i)
    have qi := injective_of_outer_four (hq ▸ (mem_powersetCard.mp hQ).2)
    apply apex_bound X A q gp (filter_subset _ _) (fun i => (mem_powersetCard.mp hQ).1 (qm i)) qi diag _ _ bad
    · intro a ha i eq
      exact (mem_filter.mp ha).2.1 (eq ▸ qm i)
    · intro a ha
      obtain ⟨aX,acy⟩ := mem_filter.mp ha
      obtain ⟨r,h⟩ := cycleApex_ordered gp.2 hr aX hQ acy q hq diag
      refine ⟨r,?_,?_⟩
      · have z := h 0
        change OnCircleOfRadius {a,q 0,q 1} r at z
        rwa [Finset.pair_comm (q 1) (q 0)]
      · exact h 1
  · change A.card≤20
    simp [not_nonempty_iff_eq_empty.mp any]

end CircumradiusCycles
