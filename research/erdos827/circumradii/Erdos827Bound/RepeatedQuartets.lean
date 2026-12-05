import Erdos827Bound.HeavyDeficiency
/-! The remaining scalar allowance for repeated bad pairs on the same quartet. -/
open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosThirtySeven

noncomputable def repeatedQuartets (X : Finset Plane) :=
  (samePairs rad X 4).card-(poor4 rad X).card

private theorem budget_with_repetition {X : Finset Plane} {B : ℕ} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y)
    (cycleCap : ∀Q∈X.powersetCard 4,(X.filter (cycleApex rad Q)).card ≤ 10)
    (budget : 2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card) ≤ B + 33*7770) :
    6914412+2647*deficiency X+538*repeatedQuartets X ≤ 145*B := by
  classical
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have crossing := Erdos827Bound.degree_six_cut_bound
    (F:=poor4 rad X) (X:=X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have wedge := aggregate_wedge_bound_cap 10 geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    cycleCap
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
  have card3 : (X.powersetCard 3).card=7770 := by rw [card_powersetCard,size];rfl
  have card5 : (X.powersetCard 5).card=435897 := by rw [card_powersetCard,size];rfl
  rw [card3] at wedge strong
  rw [card5] at cov
  have defn := deficiency_eq gp size
  have dLe : (poor4 rad X).card ≤ (samePairs rad X 4).card := card_image_le
  have loss := Nat.sub_add_cancel dLe
  let H := (samePairs rad X 4).card-(poor4 rad X).card
  change H+(poor4 rad X).card=(samePairs rad X 4).card at loss
  change 20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+112*H+15*7770 at wedge
  change 6914412+2647*deficiency X+538*H ≤ 145*B
  linarith only [defn,loss,cov,budget,wedge,strong]

theorem repeated_tradeoff {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    7107552+2647*deficiency X+538*repeatedQuartets X ≤ 3480*totalTail X := by
  have cap (Q) (hQ : Q∈X.powersetCard 4) : (X.filter (cycleApex rad Q)).card ≤ 10 :=
    ThresholdConicGP.cycleApex_count_of (GPMagnitude.conic_fifteen GPMagnitude.signed_eight) (by decide)
      gp (fun _ ht h3 => on_rad gp ht h3) hQ bad
  have raw := tail_fan_budget sz gp
  by_cases cheap : 24*totalTail X ≤ 1332
  · have h := budget_with_repetition (B:=0) sz gp bad cap (by omega)
    omega
  have h := budget_with_repetition (B:=24*totalTail X-1332) sz gp bad cap (by omega)
  omega

theorem extremal_repetition {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    2647*deficiency X+538*repeatedQuartets X ≤ 33408 ∧ repeatedQuartets X ≤ 62 := by
  have b := repeated_tradeoff sz gp bad
  have h := tail_le_heavy sz gp
  omega

end ErdosThirtySeven
