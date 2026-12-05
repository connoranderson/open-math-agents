import Erdos827Bound.Deficiency37
import Erdos827Bound.Shadow37Strong
import FiftyNineFull
import ConicCap14

/-! Necessary joint excess and deficiency inequalities for a non-rainbow 37-set. -/

open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii

namespace ErdosThirtySeven

/-- The upper envelope of the six lower bounds for the excess of a bad configuration. -/
def frontier (D X : ℕ) : Prop :=
  213791661+105041*D ≤ 5510*X ∧
  346431+211*D ≤ 10*X ∧
  4862133+4273*D ≤ 190*X ∧
  139*D ≤ 5*X+163836 ∧
  147*D ≤ 5*X+282828 ∧
  31*D ≤ X+86580

private theorem frontier_arithmetic {E P S H G D X A : ℕ}
    (defn : A+2*E=22644) (loss : H+D=E)
    (cov : 435897+S ≤ G+P) (fan : 2*(2*E+P) ≤ X+33*7770)
    (wedge : 20*E ≤ 5*S+152*H+15*7770)
    (cross : 145*G+108*D ≤ 145*(25*D+6*7770)+135*7770)
    (tang : ∀ j : ℕ,5*G+8*j*D ≤ 165*D+j*(j+1)*7770) :
    frontier A X := by
  have a0 := tang 0
  have a1 := tang 1
  have a2 := tang 2
  have a3 := tang 3
  have a4 := tang 4
  unfold frontier
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [defn,loss,cov,fan,wedge,cross,Nat.zero_le S]
  · linarith only [defn,loss,cov,fan,wedge,a4,Nat.zero_le S]
  · linarith only [defn,loss,cov,fan,wedge,a3,Nat.zero_le S]
  · linarith only [defn,loss,cov,fan,a2,Nat.zero_le S,Nat.zero_le H]
  · linarith only [defn,loss,cov,fan,a1,Nat.zero_le S,Nat.zero_le H]
  · linarith only [defn,loss,cov,fan,a0,Nat.zero_le S,Nat.zero_le H]

/-- A 37-point set outside the stated joint deficiency/excess region has a rainbow five-set. -/
theorem frontier_of_apex_budget {X : Finset Plane} {B : ℕ} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y)
    (budget : 2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card) ≤ B + 33*7770) :
    frontier (deficiency X) B := by
  classical
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have crossing := Erdos827Bound.degree_six_cut_bound
    (F:=poor4 rad X) (X:=X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have wedge := aggregate_wedge_bound_cap 14 geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    (fun _ hQ => CircumradiusCycles.cycleApex_count14 gp hr hQ bad)
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)
  have colorBad : ∀ Y⊆X,Y.card=5 → ∃ T⊆Y, ∃ U⊆Y,T.card=3 ∧ U.card=3 ∧ rad T=rad U ∧ T≠U := by
    intro Y sub h5
    by_contra! col
    apply bad ⟨Y,sub,h5,?_⟩
    intro T hT U hU ht hu ne r tr ur
    exact ne (col T hT U hU ht hu ((rad_agrees gp (hT.trans sub) ht tr).trans
      (rad_agrees gp (hU.trans sub) hu ur).symm))
  have cov := Erdos827Bound.no_rainbow_coverage colorBad
  have strong := Erdos827Bound.shadow37_strengthened size Erdos827Bound.poor4_subset crossing
  have tg := (Erdos827Bound.shadow37_slack size (Erdos827Bound.poor4_subset (c:=rad))).2.2
  have card3 : (X.powersetCard 3).card=7770 := by rw [card_powersetCard,size];rfl
  have card5 : (X.powersetCard 5).card=435897 := by rw [card_powersetCard,size];rfl
  rw [card3] at wedge strong
  simp only [card3] at tg
  rw [card5] at cov
  exact frontier_arithmetic (deficiency_eq gp size) (Nat.sub_add_cancel card_image_le)
    cov budget wedge strong tg

theorem frontier_of_no_rainbow {X : Finset Plane} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    frontier (deficiency X) (excess X) := by
  apply frontier_of_apex_budget size gp bad
  rw [excess_eq_fan gp]
  exact Erdos827Bound.excess_fan37 rad size

end ErdosThirtySeven
