import Erdos827Bound.ConflictCover
import Erdos827Bound.FanBudget

open Finset LinkWedges
namespace Erdos827Bound

/-- The formal 60-point count, with only the wedge estimate as input. -/
theorem rainbow60_of_wedge {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hX : #X = 60)
    (hw : 20*#(samePairs c X 4) ≤ 5*#(covered c X) +
      212*(#(samePairs c X 4)-#(poor4 c X)) + 15*#(X.powersetCard 3)) :
    ∃ Y ⊆ X, #Y = 5 ∧ ∀ T ⊆ Y, ∀ U ⊆ Y, #T = 3 → #U = 3 → c T = c U → T = U := by
  classical
  by_contra! hb
  have hcover := no_rainbow_coverage hb
  have he := edge_pairs60 cap hX
  have hl := common_vertex_budget60 cap hX
  have hs := shadow60 hX (poor4_subset (X := X) (c := c))
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have hC : #(covered c X) ≤ #(samePairs c X 5) := card_le_card (filter_subset _ _)
  have h3 : #(X.powersetCard 3) = 34220 := by rw [card_powersetCard,hX]; rfl
  have h5 : #(X.powersetCard 5) = 5461512 := by rw [card_powersetCard,hX]; rfl
  rw [h5] at hcover
  rw [h3] at hs hw
  exact impossible60 _ _ _ _ _ _ (Nat.add_sub_of_le hD) he hl hs hC hw hcover

end Erdos827Bound
