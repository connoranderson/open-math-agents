import NineQuartets
import NineCutBound
import Erdos827Bound.Count59
import SixtyFull

/-! Transfer the finite Johnson expansion estimate to the Euclidean 59-point theorem. -/

open Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosFiftyNine

/-- The remaining finite estimate, stated for nine labels drawn from the ambient plane. -/
def NineExpansion : Prop :=
  ∀ (B : Finset Plane), B.card=9 → ∀ A ⊆ B.powersetCard 3,
    18 ≤ ((B.powersetCard 4).filter (fun Q => ∀ T∈Q.powersetCard 3, T∉A)).card →
    108*A.card ≤ 29*(∑ T∈A, (((B.powersetCard 3)\A).filter (fun U => (T∩U).card=2)).card)

theorem rainbow_of_nine_expansion (expand : NineExpansion) (X : Finset Plane)
    (size : X.card=59) (gp : InGeneralPosition (X : Set Plane)) :
    ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  by_contra bad
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have crossing := Erdos827Bound.degree_six_cut_bound
    (F:=poor4 rad X) (X:=X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB) expand
  have wedge := aggregate_wedge_bound geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    (fun _ hQ => CircumradiusCycles.cycleApex_count gp hr hQ bad)
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)
  obtain ⟨Y,sub,hy,col⟩ := Erdos827Bound.rainbow59_of_crossing geom size crossing wedge
  refine bad ⟨Y,sub,hy,?_⟩
  intro T ht U hu t3 u3 ne r tr ur
  exact ne (col T ht U hu t3 u3 ((rad_agrees gp (ht.trans sub) t3 tr).trans
    (rad_agrees gp (hu.trans sub) u3 ur).symm))

theorem n_five_le_fifty_nine_of_expansion (expand : NineExpansion) : Erdos827.n 5 ≤ 59 :=
  Erdos827.n_le (rainbow_of_nine_expansion expand)

end ErdosFiftyNine
