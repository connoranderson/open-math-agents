import Erdos827Bound.ShadowOrder
import Erdos827Bound.NineYield
/-! The degree-six Johnson expansion gives additional room in the 60-point fan count. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine LinkWedges Erdos827Bound CircumradiusColour
namespace ConicExtent

theorem cap30_sixty {α κ : Type*} [DecidableEq α] [DecidableEq κ] {X : Finset α}
    {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=60)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      312*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    1988 ≤ #(rainbowFives c X) := by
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

theorem from35 {L : ℕ} (bound : QuadraticAt 35 L) (lim : L ≤ 1988)
    {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    L ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have crossing := degree_six_cut_bound (F:=poor4 rad X) poor4_subset
    (fun _ hB => nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have many := cap30_sixty geom sz crossing (wedge_if_few (K:=30) bound gp small)
  rw [← distinctFives_eq_colours gp] at many
  omega

theorem eighteen_hundred_sixty_eight_at_60 {X : Finset Plane} (sz : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 1868 ≤ (distinctFives X).card := by
  have s33 := (nine_levels Signed.Nine.magnitude_nine).2
  have s34 : QuadraticAt 34 1601 := conic_step s33 (by decide) (by
    intro m h;change 34*1365 ≤ m*29 at h;omega)
  have s35 : QuadraticAt 35 1868 := conic_step s34 (by decide) (by
    intro m h;change 35*1601 ≤ m*30 at h;omega)
  exact from35 s35 (by decide) sz gp

end ConicExtent
