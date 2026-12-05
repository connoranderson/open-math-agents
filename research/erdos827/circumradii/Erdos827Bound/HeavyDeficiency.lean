import Erdos827Bound.GPEightYield
import Erdos827Bound.HeavySaturation

/-! Tradeoffs between the deficiency, heavy radii, and saturated radii in
a 37-point configuration without a rainbow five. -/
open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosThirtySeven

private theorem budget37 {X : Finset Plane} {B : ℕ} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y)
    (cycleCap : ∀Q∈X.powersetCard 4,(X.filter (cycleApex rad Q)).card ≤ 10)
    (budget : 2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card) ≤ B + 33*7770) :
    6914412+2647*deficiency X ≤ 145*B := by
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
  linarith only [defn,loss,cov,budget,wedge,strong,Nat.zero_le H]

theorem tail_deficiency {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    7107552+2647*deficiency X ≤ 3480*totalTail X := by
  have cap (Q) (hQ : Q∈X.powersetCard 4) : (X.filter (cycleApex rad Q)).card ≤ 10 :=
    ThresholdConicGP.cycleApex_count_of (GPMagnitude.conic_fifteen GPMagnitude.signed_eight) (by decide)
      gp (fun _ ht h3 => on_rad gp ht h3) hQ bad
  have raw := tail_fan_budget sz gp
  by_cases cheap : 24*totalTail X ≤ 1332
  · have h := budget37 (B:=0) sz gp bad cap (by omega)
    omega
  have h := budget37 (B:=24*totalTail X-1332) sz gp bad cap (by omega)
  omega

private theorem profile {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    {k C : ℕ} (bound : ∀m : ℕ, m≤36 →
      tailWeight m ≤ C*(if 13 ≤ m then 1 else 0)+(36-C)*(if k ≤ m then 1 else 0)) :
    totalTail X ≤ C*heavyCount X+(36-C)*countAbove X k := by
  classical
  have counts (j : ℕ) : countAbove X j=∑a∈X,∑r∈radii X,if j ≤ (fanPairs X a r).card then (1:ℕ) else 0 := by
    simp [countAbove]
  change totalTail X ≤ C*countAbove X 13+(36-C)*countAbove X k
  simp only [totalTail,counts,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro r _
  have cap := Erdos827Bound.fan_count_le (CircumradiusColour.cap gp) ha r
  rw [←fanPairs_card gp ha,sz] at cap
  exact bound _ cap

theorem heavy_saturation_tradeoff {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    7107552+2647*deficiency X ≤ 118320*heavyCount X+6960*countAbove X 36 := by
  have t := tail_deficiency sz gp bad
  have p := profile (k:=36) (C:=34) sz gp (fun m hm => by interval_cases m <;> decide)
  omega

theorem extremal_fifty_seven {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    deficiency X ≤ 12 ∧ countAbove X 32=57 ∧ 53≤countAbove X 36 := by
  have t := tail_deficiency sz gp bad
  have u := tail_le_heavy sz gp
  have p := profile (k:=32) (C:=26) sz gp (fun m hm => by interval_cases m <;> decide)
  have q := heavy_saturation_tradeoff sz gp bad
  have upper : countAbove X 32≤heavyCount X := by
    apply sum_le_sum
    intro a _
    apply card_le_card
    intro r hr
    obtain ⟨mem,h⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem,by omega⟩
  omega

theorem no_saturated_star {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (ns : countAbove X 36=0) :
    61 ≤ heavyCount X := by
  have h := heavy_saturation_tradeoff sz gp bad
  omega

end ErdosThirtySeven
