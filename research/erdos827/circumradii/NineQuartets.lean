import Erdos827Bound.Rainbow61
import WedgeAmbient

/-! A set of nine vertices has at least eighteen four-sets with no repeated triangle color. -/
open Finset LinkWedges

namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
variable {X B : Finset α} {c : Finset α → κ}

theorem pairCap_restrict (cap : PairCap c X) (sub : B ⊆ X) : PairCap c B := by
  intro P hP h₂ r
  exact (card_le_card (filter_subset_filter _ (Finset.sdiff_subset_sdiff_left P sub))).trans
    (cap P (hP.trans sub) h₂ r)

theorem nine_good_quartets (hB : B.card = 9) (cap : PairCap c B) :
    18 ≤ (B.powersetCard 4 \ poor4 c B).card := by
  classical
  have edge := edge_parity cap
  rw [card_powersetCard, hB] at edge
  have e : (samePairs c B 4).card ≤ 108 := edge
  have hD : (poor4 c B).card ≤ 108 := card_image_le.trans e
  rw [card_sdiff_of_subset poor4_subset, card_powersetCard, hB]
  change 18 ≤ 126 - _
  omega

theorem nine_good_quartets_global (cap : PairCap c X) {B : Finset α} (hB : B ∈ X.powersetCard 9) :
    18 ≤ (B.powersetCard 4 \ poor4 c X).card := by
  classical
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hB
  refine (nine_good_quartets size (pairCap_restrict cap sub)).trans (card_le_card ?_)
  intro Q hQ
  obtain ⟨h4, good⟩ := mem_sdiff.mp hQ
  refine mem_sdiff.mpr ⟨h4, fun h => good ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨p, localize_pair hp (mem_powersetCard.mp h4).1, rfl⟩

theorem nine_good_quartets_ambient (hB : B.card = 9) (sub : B ⊆ X) (cap : PairCap c X)
    {A : Finset (Finset α)}
    (extend : ∀ T ∈ A, ∀ Q ∈ B.powersetCard 4, T ⊆ Q → Q ∈ poor4 c X) :
    18 ≤ ((B.powersetCard 4).filter (fun Q => ∀ T ∈ Q.powersetCard 3, T ∉ A)).card := by
  classical
  refine (nine_good_quartets hB (pairCap_restrict cap sub)).trans (card_le_card ?_)
  intro Q hQ
  obtain ⟨h4, good⟩ := mem_sdiff.mp hQ
  refine mem_filter.mpr ⟨h4, fun T ht ha => good ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp (extend T ha Q h4 (mem_powersetCard.mp ht).1)
  exact mem_image.mpr ⟨p, localize_pair hp (mem_powersetCard.mp h4).1, rfl⟩

end Erdos827Bound
