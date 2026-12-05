import Erdos827Bound.LongLinks

/-! Consequences of a thirteen-point conic threshold for any 37-point counterexample. -/
open Classical Finset Erdos827 LinkWedges EuclideanGeometry CircumradiusColour RectangularCircumradii FanStability
namespace ErdosThirtySeven
theorem budget_thirteen {X : Finset Plane} {B : ℕ} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y)
    (cycleCap : ∀Q∈X.powersetCard 4,(X.filter (cycleApex rad Q)).card ≤ 8)
    (budget : 2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card) ≤ B + 33*7770) :
    6914412+2647*deficiency X+1698*repeatedQuartets X ≤ 145*B := by
  classical
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have crossing := Erdos827Bound.degree_six_cut_bound
    (F:=poor4 rad X) (X:=X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have wedge := aggregate_wedge_bound_cap 8 geom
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
  change 20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+92*H+15*7770 at wedge
  change 6914412+2647*deficiency X+1698*H ≤ 145*B
  linarith only [defn,loss,cov,budget,wedge,strong]

theorem repeated_thirteen (hyp : ThresholdConicGP.Bound 13) {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    7107552+2647*deficiency X+1698*repeatedQuartets X ≤ 3480*totalTail X := by
  have cap (Q) (hQ : Q∈X.powersetCard 4) : (X.filter (cycleApex rad Q)).card ≤ 8 :=
    ThresholdConicGP.cycleApex_count_of hyp (by decide)
      gp (fun _ ht h3 => on_rad gp ht h3) hQ bad
  have raw := tail_fan_budget sz gp
  by_cases cheap : 24*totalTail X ≤ 1332
  · have h := budget_thirteen (B:=0) sz gp bad cap (by omega)
    omega
  have h := budget_thirteen (B:=24*totalTail X-1332) sz gp bad cap (by omega)
  omega


theorem extremal_repetition_thirteen (hyp : ThresholdConicGP.Bound 13) {X : Finset Plane}
    (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    2647*deficiency X+1698*repeatedQuartets X≤33408 ∧ repeatedQuartets X≤19 := by
  have t := repeated_thirteen hyp sz gp bad
  have u := tail_le_heavy sz gp
  omega

theorem short_color_thirteen (hyp : ThresholdConicGP.Bound 13) {X : Finset Plane} (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    (∑a∈X,((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card) ≤ 8*repeatedQuartets X := by
  classical
  let cost (Q : Finset Plane) := (samePairs rad Q 4).card-1
  have hr : ∀ T⊆X,T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3=>on_rad gp ht h3
  have boundQ (Q : Finset Plane) (hq : Q∈X.powersetCard 4) : (∑a∈X,(shortColors X Q a).card) ≤ 8*cost Q := by
    obtain ⟨qx,q4⟩:=mem_powersetCard.mp hq
    have each (a : Plane) (_ : a∈X) : (shortColors X Q a).card ≤
        (if a∈Q then (triPalette X Q).card else 0)+(if cycleApex rad Q a then 1 else 0) := by
      have u := card_union_le (if a∈Q then triPalette X Q else ∅) (if cycleApex rad Q a then quadPalette X Q a else ∅)
      change (shortColors X Q a).card ≤ _ at u
      have small:=quad_palette_card X Q q4 a
      split_ifs at * <;> simp_all <;> omega
    have localBound := sum_le_sum each
    have triTotal : (∑a∈X,if a∈Q then (triPalette X Q).card else 0) =4*(triPalette X Q).card := by
      have mask : X.filter (·∈Q)=Q := by
        ext p;exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨qx h,h⟩⟩
      rw [sum_ite,mask];simp [q4]
    rw [sum_add_distrib,triTotal,sum_boole] at localBound
    have tri := tri_palette_surplus X Q q4
    change 2*(triPalette X Q).card≤cost Q at tri
    have c := ThresholdConicGP.cycleApex_count_of hyp (show 5≤13 by decide) gp hr hq bad
    change (X.filter (cycleApex rad Q)).card ≤ 8 at c
    by_cases no : cost Q = 0
    · have noCycle : X.filter (cycleApex rad Q)=∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨a,ha⟩
        obtain ⟨ax,cy⟩:=mem_filter.mp ha
        have pair:=CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ax hq cy
        rw [←samePairs_quartet_fiber hq] at pair
        dsimp [cost] at no
        omega
      rw [noCycle,card_empty] at localBound
      omega
    · have both := localBound.trans (Nat.add_le_add_left c _)
      by_cases one : cost Q=1 <;> omega
  have step := sum_le_sum (s:=X) (fun a _=> (card_biUnion_le :
    ((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card ≤ ∑Q∈X.powersetCard 4,(shortColors X Q a).card))
  rw [sum_comm] at step
  have endBound := sum_le_sum boundQ
  rw [←mul_sum] at endBound
  change _≤8*(∑Q∈X.powersetCard 4,((samePairs rad Q 4).card-1)) at endBound
  rw [quartet_surplus] at endBound
  exact step.trans endBound

theorem extremal_long_thirteen (hyp : ThresholdConicGP.Bound 13) {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    954 ≤ ∑a∈X,(longLight X a).card ∧ ∃a∈X,26 ≤ (longLight X a).card := by
  classical
  have inc (a : Plane) (ha : a∈X) : (closedLight X a).card≤(longLight X a).card+
      ((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card :=
    card_le_card_sdiff_add_card
  have compare := sum_le_sum inc
  rw [sum_add_distrib] at compare
  change closedCount X≤_ at compare
  have short := short_color_thirteen hyp gp bad
  have lower := closed_links_tradeoff sz gp
  have t := repeated_thirteen hyp sz gp bad
  have u := tail_le_heavy sz gp
  have trade : 2647*deficiency X+1698*repeatedQuartets X≤33408 := by omega
  have d12 := (extremal_fifty_seven sz gp bad minimum).1
  have both : deficiency X+8*repeatedQuartets X≤152 := by
    by_cases less : repeatedQuartets X≤18 <;> omega
  have bnd : 954≤∑a∈X,(longLight X a).card := by omega
  refine ⟨bnd,?_⟩
  by_contra! all
  have h := sum_le_sum (s:=X) (fun a ha=>Nat.le_of_lt_succ (all a ha))
  rw [sum_const_nat (m:=25) (fun _ _=>rfl),sz] at h
  omega

end ErdosThirtySeven
