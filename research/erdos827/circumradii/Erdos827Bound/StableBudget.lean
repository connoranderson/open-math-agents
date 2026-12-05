import Erdos827Bound.SteinerParity
import Erdos827Bound.ConicGrowth
/-! The 59-point fan budget improves by at least 84 because a Steiner triple
system covering all but one possible edge cannot exist on 59 vertices. -/
open Finset LinkWedges
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private noncomputable def atApex (c : Finset α → κ) (X : Finset α) (a : α) := by
  classical
  exact (samePairs c X 4 ∪ samePairs c X 5).filter (fun p => ∀ T∈p,a∈T)

private theorem atApex_count {c : Finset α → κ} {X : Finset α} (a : α) : #(atApex c X a) ≤ fanSum c X a := by
  classical
  let K := (X.powersetCard 3).image c
  let F (k : κ) := (star c X a k).powersetCard 2
  have incl : atApex c X a ⊆ K.biUnion F := by
    intro p hp
    obtain ⟨hP,hA⟩ := mem_filter.mp hp
    obtain ⟨k,hk⟩ : ∃ k, p∈samePairs c X k := by
      rcases mem_union.mp hP with h|h
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
    obtain ⟨ht,h2,hm,_⟩ := mem_samePairs.mp hk
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < #p)
    exact mem_biUnion.mpr ⟨c T,mem_image_of_mem _ (mem_powersetCard.mpr (ht T hT)),
      mem_powersetCard.mpr ⟨fun U hU => mem_filter.mpr ⟨mem_powersetCard.mpr (ht U hU),
        hA U hU,hm U hU T hT⟩,h2⟩⟩
  have halt := (card_le_card incl).trans card_biUnion_le
  simp only [F,card_powersetCard] at halt
  exact halt

theorem global_budget {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) : 2*(samePairs c X 4).card+(samePairs c X 5).card ≤ 2754626 := by
  classical
  let D := X.filter (fun a => fanSum c X a ≤ 46662)
  have ge : 3 ≤ D.card := three_defective cap sz
  have loc (a : α) (ha : a∈X) : fanSum c X a+28*(if fanSum c X a ≤ 46662 then 1 else 0) ≤ 46690 := by
    split_ifs with low
    · omega
    · simpa using fanSum_le cap sz ha
  have h := sum_le_sum (s:=X) loc
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,sz,sum_boole] at h
  change (∑a∈X,fanSum c X a)+28*D.card ≤ 59*46690 at h
  have incl := sum_le_sum (s:=X) (fun a _ => atApex_count (c:=c) (X:=X) a)
  have total := Erdos827Bound.fan_identity c X
  change (∑a∈X,(atApex c X a).card)=_ at total
  omega

open Erdos827Bound in
theorem many_rainbows {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : X.card=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      212*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    368 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := global_budget cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega

open Classical EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine CircumradiusColour

theorem from_conic {L : ℕ} (count : ConicYield.QuadraticCount L) (lim : L ≤ 368)
    {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    L ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X,T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  have crossing := Erdos827Bound.degree_six_cut_bound (F:=poor4 rad X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have wedge := aggregate_wedge_bound geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    (fun _ hQ => ConicYield.cycle_cap_of count gp hr hQ small)
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)
  have many := many_rainbows geom sz crossing wedge
  rw [← distinctFives_eq_colours gp] at many
  omega

theorem three_hundred_four_at_59 (nine : ConicGrowth.Selection 9) {X : Finset Plane} (sz : X.card=59)
    (gp : InGeneralPosition (X:Set Plane)) : 304 ≤ (distinctFives X).card :=
  from_conic (ConicGrowth.three_hundred_four_of_nine nine) (by decide) sz gp

end FanStability
