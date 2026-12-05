import Erdos827Bound.HeavyTail
import Erdos827Bound.ConicGrowth
import ConicNineteen
import ThresholdConic
/-! Quantitative consequences of improved standard conic thresholds on 37 points. -/
open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosThirtySeven
private theorem affected_budget {X : Finset Plane} {B K : ℕ} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬ ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y)
    (cycleCap : ∀Q∈X.powersetCard 4,(X.filter (cycleApex rad Q)).card ≤ K)
    (budget : 2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card) ≤ B + 33*7770) :
    (K ≤ 12 → 211087701+88906*deficiency X ≤ 4785*B) ∧
    (K ≤ 10 → 6914412+2647*deficiency X ≤ 145*B) := by
  classical
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have crossing := Erdos827Bound.degree_six_cut_bound
    (F:=poor4 rad X) (X:=X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have wedge := aggregate_wedge_bound_cap K geom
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
  have tg := (Erdos827Bound.shadow37_slack size (Erdos827Bound.poor4_subset (c:=rad))).2.2
  have card3 : (X.powersetCard 3).card=7770 := by rw [card_powersetCard,size];rfl
  have card5 : (X.powersetCard 5).card=435897 := by rw [card_powersetCard,size];rfl
  rw [card3] at wedge strong
  simp only [card3] at tg
  rw [card5] at cov
  have defn := deficiency_eq gp size
  have dLe : (poor4 rad X).card ≤ (samePairs rad X 4).card := card_image_le
  have loss := Nat.sub_add_cancel dLe
  let H := (samePairs rad X 4).card-(poor4 rad X).card
  change H+(poor4 rad X).card=(samePairs rad X 4).card at loss
  change 20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+(10*K+12)*H+15*7770 at wedge
  constructor
  · intro le
    have w := Nat.mul_le_mul_right H (by omega : 10*K+12≤132)
    linarith only [defn,loss,cov,budget,wedge,w,strong,Nat.zero_le (covered rad X).card]
  · intro le
    have w := Nat.mul_le_mul_right H (by omega : 10*K+12≤112)
    linarith only [defn,loss,cov,budget,wedge,w,strong,Nat.zero_le H]


/-- A selector on nine distinct magnitudes gives a conic threshold of seventeen. -/
theorem conic_seventeen (sel : ConicGrowth.Selection 9) : ThresholdConic.Bound 17 := by
  intro T nz size
  have n := ConicSigns.card_squares T
  obtain ⟨B,sub,b9⟩ := exists_subset_card_eq (show 9≤(ConicSigns.squares T).card by omega)
  let x := B.orderEmbOfFin b9
  have pre (i : Fin 9) : ∃t∈T,t^2=x i := mem_image.mp (sub (B.orderEmbOfFin_mem b9 i))
  choose t ht he using pre
  have ti : Function.Injective t := fun i j eq => x.injective
    ((he i).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (he j)))
  have hp (i : Fin 9) : 0<x i := he i ▸ sq_pos_of_ne_zero (nz _ (ht _))
  obtain ⟨f,fi,good⟩ := sel x hp x.strictMono
  let u := t ∘ f
  have ui := ti.comp fi
  have form : (fun i : Fin 5 => (u i)^2)=x ∘ f := funext (fun i => he _)
  refine ⟨univ.image (fun i => point (u i)),?_,?_,squared_parameters_good _ (fun i => nz _ (ht _)) ui (form ▸ good)⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (ht _)
  · rw [card_image_of_injective _ (fun i j e => ui (congrArg (fun p : Plane => p 0) e))];simp

theorem expensive_of_seventeen (hyp : ThresholdConic.Bound 17)
    {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    211087701+88906*deficiency X ≤ 4785*excess X ∧ 53 ≤ heavyCount X := by
  have cap (Q) (hQ : Q∈X.powersetCard 4) : (X.filter (cycleApex rad Q)).card ≤ 12 :=
    ThresholdConic.cycleApex_count_of hyp (by decide) gp (fun _ ht h3 => on_rad gp ht h3) hQ bad
  have fan := Erdos827Bound.excess_fan37 rad size
  rw [← excess_eq_fan gp] at fan
  refine ⟨(affected_budget size gp bad cap fan).1 (by decide),?_⟩
  by_contra! few
  have tail := tail_le_heavy size gp
  have bd := tail_fan_budget size gp
  have h := (affected_budget (B:=44114) size gp bad cap (by omega)).1 (by decide)
  omega

theorem expensive_of_fifteen (hyp : ThresholdConicGP.Bound 15)
    {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    6914412+2647*deficiency X ≤ 145*excess X ∧ 57 ≤ heavyCount X := by
  have cap (Q) (hQ : Q∈X.powersetCard 4) : (X.filter (cycleApex rad Q)).card ≤ 10 :=
    ThresholdConicGP.cycleApex_count_of hyp (by decide) gp (fun _ ht h3 => on_rad gp ht h3) hQ bad
  have fan := Erdos827Bound.excess_fan37 rad size
  rw [← excess_eq_fan gp] at fan
  refine ⟨(affected_budget size gp bad cap fan).2 (by decide),?_⟩
  by_contra! few
  have tail := tail_le_heavy size gp
  have bd := tail_fan_budget size gp
  have h := (affected_budget (B:=47685) size gp bad cap (by omega)).2 (by decide)
  omega

end ErdosThirtySeven
