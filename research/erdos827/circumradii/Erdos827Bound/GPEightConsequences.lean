import Erdos827Bound.GPSignedExtent
/-! Consequences of a rainbow five on eight distinct signed magnitudes in general position. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine LinkWedges Erdos827Bound CircumradiusColour
namespace GPMagnitude
theorem cap29_sixty {α κ : Type*} [DecidableEq α] [DecidableEq κ] {X : Finset α}
    {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=60)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      302*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    4563 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow_order_strengthened (n:=48) sz (poor4_subset (c:=c)) crossing
  have ed := edge_pairs60 cap sz
  have fa := common_vertex_budget60 cap sz
  have d : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=34220 := by rw [card_powersetCard,sz];rfl
  have h5 : #(X.powersetCard 5)=5461512 := by rw [card_powersetCard,sz];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega


theorem at_59_of_eight (hyp : Eight) {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    452 ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have smaller : QuadraticAt 26 452 := by
    intro S o w b hw hb gs size curve
    have q := eight_hundred hyp S o w b hw hb gs (by omega) curve
    omega
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have many := FanStability.cap21_six geom sz cross (wedge_if_few (K:=21) smaller gp small)
  rw [← distinctFives_eq_colours gp] at many
  omega

theorem at_60_of_eight (hyp : Eight) {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    4200 ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have many := cap29_sixty geom sz cross (wedge_if_few (K:=29) (thirtyfour_of_eight hyp) gp small)
  rw [← distinctFives_eq_colours gp] at many
  omega

theorem conic_fifteen (hyp : Eight) : ThresholdConicGP.Bound 15 := by
  intro T nz size gp
  apply hyp T nz gp
  have cap := ConicSigns.card_squares T
  change T.card ≤ 2*(T.image (fun t => t^2)).card at cap
  omega

theorem at_37_of_eight (hyp : Eight) {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    6914412+2647*ErdosThirtySeven.deficiency X ≤ 145*ErdosThirtySeven.excess X ∧
      57 ≤ ErdosThirtySeven.heavyCount X :=
  ErdosThirtySeven.expensive_of_fifteen (conic_fifteen hyp) sz gp bad

end GPMagnitude
