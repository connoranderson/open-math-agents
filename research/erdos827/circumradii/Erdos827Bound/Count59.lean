import Erdos827Bound.FanSharp
import Erdos827Bound.Shadow59

open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- The four independent savings sufficient to cover the 5133-five-set gap in the
59-point estimate, with the fractional wedge inequality kept at its original scale. -/
theorem rainbow59_of_savings {X : Finset α} {c : Finset α → κ} (hn : #X=59)
    (e l s w : ℕ)
    (edge : #(samePairs c X 4)+e ≤ 47908)
    (fan : 2*#(samePairs c X 4)+#(samePairs c X 5)+l ≤ 2754710)
    (shadow : #(upperShadow X (poor4 c X))+s ≤ 47*#(poor4 c X)+6*#(X.powersetCard 3))
    (wedge : 20*#(samePairs c X 4)+w ≤ 5*#(covered c X)+
      212*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3))
    (saving : 25665 < 205*e+5*l+5*s+w+23*(#(samePairs c X 4)-#(poor4 c X))) :
    ∃ Y⊆X, #Y=5 ∧ ∀ T⊆Y, ∀ U⊆Y, #T=3 → #U=3 → c T=c U → T=U := by
  classical
  by_contra! hbad
  have cover := no_rainbow_coverage hbad
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at wedge shadow
  rw [h5] at cover
  omega

/-- At 59 the strengthened shadow and the geometric wedge estimate leave enough margin
for a rainbow five-set, using sharp bounds for both kinds of collision. -/
theorem rainbow59_of_crossing {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      212*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    ∃ Y⊆X, #Y=5 ∧ ∀ T⊆Y, ∀ U⊆Y, #T=3 → #U=3 → c T=c U → T=U := by
  classical
  by_contra! hbad
  have cover := no_rainbow_coverage hbad
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := fan_sharp59 cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega

end Erdos827Bound
