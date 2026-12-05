import Erdos827Bound.PaletteCover
import Erdos827Bound.NineYield

/-! Six deficient fans improve the 59-point conic multiplicity. -/
open Finset LinkWedges Erdos827Bound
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

theorem six_budget {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) : 2*(samePairs c X 4).card+(samePairs c X 5).card ≤ 2754542 := by
  classical
  let D := X.filter (fun a => fanSum c X a ≤ 46662)
  have ge : 6 ≤ D.card := six_defective cap sz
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

theorem cap21_six {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      222*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    452 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := six_budget cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega



open Classical EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine CircumradiusColour
theorem three_hundred_seventy_seven_at_59 {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    377 ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have w := ConicExtent.wedge_if_few (K:=21) (ConicExtent.nine_levels Signed.Nine.magnitude_nine).1 gp small
  have count := cap21_six geom sz cross w
  rw [← distinctFives_eq_colours gp] at count
  omega
end FanStability
