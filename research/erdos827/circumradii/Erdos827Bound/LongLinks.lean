import Erdos827Bound.ShortPalettes
/-! Positive light links without a monochromatic triangle or four-cycle
are forced in the extremal regime on 37 points. -/
open Classical Finset LinkWedges EuclideanGeometry Erdos827 CircumradiusColour RectangularCircumradii FanStability
namespace ErdosThirtySeven

noncomputable def shortColors (X Q : Finset Plane) (a : Plane) : Finset ℝ := by
  classical
  exact (if a∈Q then triPalette X Q else ∅) ∪ (if cycleApex rad Q a then quadPalette X Q a else ∅)

noncomputable def longLight (X : Finset Plane) (a : Plane) :=
  closedLight X a \ (X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)

theorem short_color_bound {X : Finset Plane} (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    (∑a∈X,((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card) ≤ 12*repeatedQuartets X := by
  classical
  let cost (Q : Finset Plane) := (samePairs rad Q 4).card-1
  have hr : ∀ T⊆X,T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3=>on_rad gp ht h3
  have boundQ (Q : Finset Plane) (hq : Q∈X.powersetCard 4) : (∑a∈X,(shortColors X Q a).card) ≤ 12*cost Q := by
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
    have cycle : (X.filter (cycleApex rad Q)).card ≤ 10*cost Q := by
      by_cases ne : (X.filter (cycleApex rad Q)).Nonempty
      · obtain ⟨a,ha⟩:=ne
        obtain ⟨ax,cy⟩:=mem_filter.mp ha
        have pair:=CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ax hq cy
        have cap := ThresholdConicGP.cycleApex_count_of (GPMagnitude.conic_fifteen GPMagnitude.signed_eight)
          (show 5≤15 by decide) gp hr hq bad
        change (X.filter (cycleApex rad Q)).card≤10 at cap
        rw [←samePairs_quartet_fiber hq] at pair
        have g : 1≤cost Q := by dsimp [cost];omega
        omega
      · simp [not_nonempty_iff_eq_empty.mp ne]
    have both := localBound.trans (Nat.add_le_add_left cycle _)
    omega
  have step := sum_le_sum (s:=X) (fun a _=> (card_biUnion_le :
    ((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card ≤ ∑Q∈X.powersetCard 4,(shortColors X Q a).card))
  rw [sum_comm] at step
  have endBound := sum_le_sum boundQ
  rw [←mul_sum] at endBound
  change _≤12*(∑Q∈X.powersetCard 4,((samePairs rad Q 4).card-1)) at endBound
  rw [quartet_surplus] at endBound
  exact step.trans endBound

theorem extremal_long {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    362 ≤ ∑a∈X,(longLight X a).card ∧ ∃a∈X,10 ≤ (longLight X a).card := by
  classical
  have inc (a : Plane) (ha : a∈X) : (closedLight X a).card≤(longLight X a).card+
      ((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card :=
    card_le_card_sdiff_add_card
  have compare := sum_le_sum inc
  rw [sum_add_distrib] at compare
  change closedCount X≤_ at compare
  have short := short_color_bound gp bad
  have lower := closed_links_tradeoff sz gp
  obtain ⟨trade,r62⟩:=extremal_repetition sz gp bad minimum
  have d12 := (extremal_fifty_seven sz gp bad minimum).1
  have both : deficiency X+12*repeatedQuartets X≤744 := by
    by_cases less : repeatedQuartets X≤61 <;> omega
  have bnd : 362≤∑a∈X,(longLight X a).card := by omega
  refine ⟨bnd,?_⟩
  by_contra! all
  have h := sum_le_sum (s:=X) (fun a ha=>Nat.le_of_lt_succ (all a ha))
  rw [sum_const_nat (m:=9) (fun _ _=>rfl),sz] at h
  omega

theorem long_spec {X : Finset Plane} {a : Plane} {r : ℝ} (light : r∈longLight X a) :
    r∈closedLight X a ∧ ∀Q∈X.powersetCard 4,
      (a∈Q → ((Q.powersetCard 3).filter (fun T=>rad T=r)).card≤2) ∧
      (cycleApex rad Q a → ((Q.powersetCard 2).filter (fun P=>rad (insert a P)=r)).card≤3) := by
  classical
  obtain ⟨cl,allowed⟩:=mem_sdiff.mp light
  refine ⟨cl,?_⟩
  intro Q hQ
  have none : r∉shortColors X Q a := fun h=>allowed (mem_biUnion.mpr ⟨Q,hQ,h⟩)
  have present := (mem_filter.mp cl).1
  constructor
  · intro aq
    by_contra! large
    apply none
    apply mem_union_left
    simp only [if_pos aq]
    exact mem_filter.mpr ⟨present,by omega⟩
  · intro cy
    by_contra! large
    apply none
    apply mem_union_right
    simp only [if_pos cy]
    exact mem_filter.mpr ⟨present,by omega⟩

end ErdosThirtySeven
