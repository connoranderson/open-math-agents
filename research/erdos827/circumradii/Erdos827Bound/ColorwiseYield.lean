import Erdos827Bound.ColorwiseDeficit
import Erdos827Bound.GPEightConsequences
/-! The improved fan budget supports larger conic multiplicities in the 59-point count. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine LinkWedges Erdos827Bound CircumradiusColour
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
theorem cap22_per_color {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      232*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    1054 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := FanStability.colorwise_fan_budget cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega




theorem one_thousand_fifty_four_of_eight (hyp : GPMagnitude.Eight) {X : Finset Plane} (sz : X.card=59)
    (gp : InGeneralPosition (X:Set Plane)) : 1054 ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have s26 : GPMagnitude.QuadraticAt 26 991 := GPMagnitude.conic_step (GPMagnitude.eight_hundred hyp) (by decide)
    (by intro m h;change 26*800 ≤ m*21 at h;omega)
  have s27 : GPMagnitude.QuadraticAt 27 1054 := GPMagnitude.conic_step s26 (by decide)
    (by intro m h;change 27*991 ≤ m*22 at h;omega)
  have many := cap22_per_color geom sz cross (GPMagnitude.wedge_if_few (K:=22) s27 gp small)
  rw [← distinctFives_eq_colours gp] at many
  omega

end FanStability
