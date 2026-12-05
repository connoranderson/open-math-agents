import Erdos827Bound.Multiple
import Erdos827Bound.ShadowOrder

/-! Combine the shadow and uncovered-pair estimates for arbitrary ground-set size. -/

open Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosFiftyEight
open Erdos827Bound

/-- A shadow-free five-set containing a repeated radius contributes a pair of
triangles whose union has size five. The unrestricted estimate only uses the
cap on the number of completions of a fixed chord at a fixed radius. -/
theorem count_of_uncovered {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    {X : Finset α} {c : Finset α → κ} {n : ℕ} (size : X.card=n+19) (cap : PairCap c X)
    (crossing : 108*shadowN6 X (poor4 c X)≤29*shadowDelta X (poor4 c X))
    (incident : 2*((samePairs c X 5)\(covered c X)).card+12*(poor4 c X).card≤
      3*(X.card-3)*(X.powersetCard 3).card) :
    290*(n+19).choose 5≤290*(rainbowFives c X).card+
      (290*n+74)*((n+19).choose 2*((n+17)/2))+(435*(n+16)+2010)*(n+19).choose 3 := by
  classical
  let D:=(poor4 c X).card
  let E:=(samePairs c X 4).card
  let G:=(upperShadow X (poor4 c X)).card
  let U:=((samePairs c X 5)\covered c X).card
  let good:=(rainbowFives c X).card
  let t:=(n+19).choose 3
  have span : X.card=n+7+12 := by omega
  have sh:=shadow_order_strengthened span (poor4_subset (c:=c)) crossing
  have cover:=count_bad_fives c X
  have sub : covered c X ⊆ samePairs c X 5:=filter_subset _ _
  have part:=card_sdiff_add_card_eq_card sub
  rw [card_powersetCard,size] at cover
  have cnt5 : (n+19).choose 5≤good+G+U := by dsimp [good,G,U];omega
  have up : 145*G+108*D≤145*(D*(n+7)+6*t)+135*t := by
    simpa [D,G,t,card_powersetCard,size] using sh
  have un : 2*U+12*D≤3*(n+16)*t := by simpa [U,D,t,card_powersetCard,size] using incident
  have de : D≤E:=card_image_le
  have edge0:=edge_parity cap
  have edge : E≤(n+19).choose 2*((n+17)/2) := by
    simpa only [E,card_powersetCard,size,show n+19-2=n+17 by omega] using edge0
  have count : 290*(n+19).choose 5≤290*good+(290*n+74)*D+(435*(n+16)+2010)*t := by
    nlinarith only [cnt5,up,un]
  exact count.trans (by gcongr;exact de.trans edge)

/-- Geometry supplies the cap and the nine-point expansion for every ground set. -/
theorem geometry_of_charge (X : Finset Plane) (gp : InGeneralPosition (X : Set Plane))
    (n : ℕ) (size : X.card=n+19)
    (incident : 2*((samePairs rad X 5)\(covered rad X)).card+12*(poor4 rad X).card≤
      3*(X.card-3)*(X.powersetCard 3).card) :
    290*(n+19).choose 5≤290*(ErdosFiftyNine.distinctFives X).card+
      (290*n+74)*((n+19).choose 2*((n+17)/2))+(435*(n+16)+2010)*(n+19).choose 3 := by
  classical
  have cap:=CircumradiusColour.cap gp
  have cut:=degree_six_cut_bound (F:=poor4 rad X) (X:=X) poor4_subset
    (fun _ hB=>nine_good_quartets_global cap hB)
    (fun _ hB _ hA hg=>JohnsonNine.expansion hB hA hg)
  rw [ErdosFiftyNine.distinctFives_eq_colours gp]
  exact count_of_uncovered size cap cut incident

end ErdosFiftyEight
#print axioms ErdosFiftyEight.geometry_of_charge
