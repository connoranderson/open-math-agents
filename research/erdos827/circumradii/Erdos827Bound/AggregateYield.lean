import Erdos827Bound.AggregatePalette
import Erdos827Bound.OddConic
/-! The improved fan budget supports larger conic multiplicities in the 59-point count. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine LinkWedges Erdos827Bound CircumradiusColour
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
theorem cap22_aggregate {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      232*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    1222 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := FanStability.aggregate_fan_budget cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega




theorem at_59_aggregate {X : Finset Plane} (sz : X.card=59)
    (gp : InGeneralPosition (X:Set Plane)) : 1222 ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have h := GPMagnitude.wedge_if_few (K:=22) GPMagnitude.at_27_on_conic gp (by omega : (distinctFives X).card<1280)
  have many := cap22_aggregate geom sz cross h
  rw [← distinctFives_eq_colours gp] at many
  omega

end FanStability
