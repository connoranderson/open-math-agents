import SevenMixedQuadratic
import Erdos827Bound.AggregatePalette
/-! Transfer the marked mixed-sign conic estimates to unrestricted planar sets. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
open LinkWedges Erdos827Bound CircumradiusColour GPMagnitude
namespace SharpHyperbola.Mixed

theorem planar59_of_conic {X : Finset Plane} {L : ℕ} (bound : QuadraticAt 26 L) (limit : L≤1516)
    (size : X.card=59) (gp : InGeneralPosition (X:Set Plane)) : L≤(distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have cap := wedge_if_few (K:=21) bound gp small
  have cover := count_bad_fives rad X
  have shadow := shadow59_strengthened size (poor4_subset (c:=rad)) cross
  have edges := edge_sharp59 geom size
  have fans := FanStability.aggregate_fan_budget geom size
  have pd : #(poor4 rad X)≤#(samePairs rad X 4) := card_image_le
  have s3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,size];rfl
  have s5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,size];rfl
  rw [s3] at shadow cap
  rw [s5,←distinctFives_eq_colours gp] at cover
  omega

theorem planar60_of_conic {X : Finset Plane} {L : ℕ} (bound : QuadraticAt 33 L) (limit : L≤7313)
    (size : X.card=60) (gp : InGeneralPosition (X:Set Plane)) : L≤(distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB) (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have cap := wedge_if_few (K:=28) bound gp small
  have cover := count_bad_fives rad X
  have shadow := shadow_order_strengthened (n:=48) size (poor4_subset (c:=rad)) cross
  have edges := edge_pairs60 geom size
  have fans := common_vertex_budget60 geom size
  have pd : #(poor4 rad X)≤#(samePairs rad X 4) := card_image_le
  have s3 : #(X.powersetCard 3)=34220 := by rw [card_powersetCard,size];rfl
  have s5 : #(X.powersetCard 5)=5461512 := by rw [card_powersetCard,size];rfl
  rw [s3] at shadow cap
  rw [s5,←distinctFives_eq_colours gp] at cover
  omega

end SharpHyperbola.Mixed
