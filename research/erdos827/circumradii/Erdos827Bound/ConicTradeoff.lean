import Erdos827Bound.ConicExtent
/-! Multiplicity bounds at 59 and 60 obtained by trading an extended conic estimate
for a larger allowable count of cycle apices. -/
open Finset LinkWedges Erdos827Bound
namespace ConicExtent
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
theorem cap28_sixty {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=60)
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      292*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    2251 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow60 hn (poor4_subset (c:=c))
  have ed := edge_pairs60 cap hn
  have fa := common_vertex_budget60 cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=34220 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5461512 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega

theorem cap21_fiftynine {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      222*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    368 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := FanStability.global_budget cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega


open Classical EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine CircumradiusColour
theorem from26 {L : ℕ} (bound : QuadraticAt 26 L) (lim : L ≤ 368)
    {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    L ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have crossing := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have w := wedge_if_few (K:=21) bound gp small
  have many := cap21_fiftynine geom sz crossing w
  rw [← distinctFives_eq_colours gp] at many
  omega

theorem from33 {L : ℕ} (bound : QuadraticAt 33 L) (lim : L ≤ 2251)
    {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    L ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have w := wedge_if_few (K:=28) bound gp small
  have many := cap28_sixty (CircumradiusColour.cap gp) sz w
  rw [← distinctFives_eq_colours gp] at many
  omega

theorem unconditional_levels : QuadraticAt 26 218 ∧ QuadraticAt 33 795 :=
  conic_levels (A:=176) ConicGrowth.one_hundred_seventy_six 218 268 327 396 476 568 674 795
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem nine_levels (nine : ConicGrowth.Selection 9) : QuadraticAt 26 377 ∧ QuadraticAt 33 1365 :=
  conic_levels (A:=304) (ConicGrowth.three_hundred_four_of_nine nine) 377 463 564 682 819 977 1158 1365
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem two_hundred_eighteen_at_59 {X : Finset Plane} (sz : X.card=59)
    (gp : InGeneralPosition (X:Set Plane)) : 218 ≤ (distinctFives X).card :=
  from26 unconditional_levels.1 (by decide) sz gp

theorem seven_hundred_ninety_five_at_60 {X : Finset Plane} (sz : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 795 ≤ (distinctFives X).card :=
  from33 unconditional_levels.2 (by decide) sz gp

theorem three_hundred_sixty_eight_at_59 (nine : ConicGrowth.Selection 9) {X : Finset Plane} (sz : X.card=59)
    (gp : InGeneralPosition (X:Set Plane)) : 368 ≤ (distinctFives X).card := by
  apply from26 (L:=368) _ (by decide) sz gp
  intro S origin w b hw hb size onC
  exact (by decide : 368≤377).trans ((nine_levels nine).1 S origin w b hw hb size onC)

theorem thirteen_hundred_sixty_five_at_60 (nine : ConicGrowth.Selection 9) {X : Finset Plane} (sz : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 1365 ≤ (distinctFives X).card :=
  from33 (nine_levels nine).2 (by decide) sz gp

end ConicExtent
