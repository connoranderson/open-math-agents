import WedgeShape

/-! Grouping wedges and pairs by their exact vertex support. -/

open Finset
namespace LinkWedges
open Classical
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
variable {c : Finset α → κ} {X Y Q : Finset α}

theorem localize_pair {k : ℕ} {p : Finset (Finset α)} (hp : p ∈ samePairs c X k)
    (hs : support p ⊆ Y) : p ∈ samePairs c Y k := by
  apply mem_samePairs.mpr
  have h := mem_samePairs.mp hp
  exact ⟨fun T ht => ⟨(subset_support ht).trans hs,(h.1 T ht).2⟩,h.2⟩

theorem samePairs_mono (h : Y ⊆ X) (k : ℕ) : samePairs c Y k ⊆ samePairs c X k := by
  intro p hp
  exact localize_pair hp ((support_subset (fun T ht => ((mem_samePairs.mp hp).1 T ht).1)).trans h)

theorem poor4_mono (h : Y ⊆ X) : poor4 c Y ⊆ poor4 c X :=
  image_subset_image (samePairs_mono h 4)

theorem covered_mono (h : Y ⊆ X) : covered c Y ⊆ covered c X := by
  intro p hp
  obtain ⟨hed,Q,hq,hsub⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨samePairs_mono h 5 hed,Q,poor4_mono h hq,hsub⟩

theorem localize_neighbor {T U : Finset α} (hu : U ∈ neighbors c X T)
    (htY : T ⊆ Y) (huY : U ⊆ Y) : U ∈ neighbors c Y T := by
  obtain ⟨hU, hne, hpair⟩ := mem_neighbors.mp hu
  exact mem_neighbors.mpr ⟨mem_powersetCard.mpr ⟨huY,(mem_powersetCard.mp hU).2⟩,
    hne,localize_pair hpair (by simpa only [support_pair] using union_subset htY huY)⟩

theorem flag_support {w : Finset α × Finset (Finset α)} (hw : w ∈ flags c X)
    (cap : ∀ P ⊆ X, P.card=2 → ∀ r, ((X \ P).filter (fun z => c (insert z P)=r)).card ≤ 2) :
    w ∈ flags c (support w.2) ∧ support w.2 ⊆ X ∧
      ((support w.2).card=4 ∨ (support w.2).card=5) := by
  rcases w with ⟨T,p⟩
  obtain ⟨hT,h2,hn⟩ := mem_flags.mp hw
  change p.card=2 at h2
  obtain ⟨U,V,huv,rfl⟩ := card_eq_two.mp h2
  have hu := hn (mem_insert_self U {V})
  have hv : V ∈ neighbors c X T := hn (by simp)
  obtain ⟨hTm,_,hs⟩ := wedge_shape cap hu hv huv
  change (T,_) ∈ flags c (support {U,V}) ∧ support {U,V} ⊆ X ∧ _
  simp only [support_pair] at *
  refine ⟨mem_flags.mpr ⟨mem_powersetCard.mpr ⟨hTm,(mem_powersetCard.mp hT).2⟩,
    card_pair huv,?_⟩, union_subset (neighbor_data hu).2.1 (neighbor_data hv).2.1,hs⟩
  intro W hW
  rcases mem_insert.mp hW with e|e
  · subst W
    exact localize_neighbor hu hTm subset_union_left
  · have same := mem_singleton.mp e
    subst W
    exact localize_neighbor hv hTm subset_union_right

/-- Every global flag is a flag on its four- or five-element support. -/
theorem flags_split
    (cap : ∀ P ⊆ X, P.card=2 → ∀ r, ((X \ P).filter (fun z => c (insert z P)=r)).card ≤ 2) :
    (flags c X).card ≤ (∑ Q ∈ X.powersetCard 4, (flags c Q).card) +
      ∑ Y ∈ X.powersetCard 5, ((flags c Y).filter (fun w => (support w.2).card=5)).card := by
  let f (w : Finset α × Finset (Finset α)) := support w.2
  have split (w) (hw : w ∈ flags c X) :
      f w ∈ X.powersetCard 4 ∪ X.powersetCard 5 := by
    have h := flag_support hw cap
    exact mem_union.mpr (h.2.2.imp (fun e => mem_powersetCard.mpr ⟨h.2.1,e⟩)
      (fun e => mem_powersetCard.mpr ⟨h.2.1,e⟩))
  have dis : Disjoint (X.powersetCard 4) (X.powersetCard 5) := by
    apply disjoint_left.mpr
    intro Q h k
    have l := (mem_powersetCard.mp h).2
    have r := (mem_powersetCard.mp k).2
    omega
  rw [card_eq_sum_card_fiberwise split, sum_union dis]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro Q hQ
    apply card_le_card
    intro w hw
    obtain ⟨hm,e⟩ := mem_filter.mp hw
    exact e ▸ (flag_support hm cap).1
  · apply sum_le_sum
    intro Y hY
    apply card_le_card
    intro w hw
    obtain ⟨hm,e⟩ := mem_filter.mp hw
    change support w.2=Y at e
    exact mem_filter.mpr ⟨e ▸ (flag_support hm cap).1, by rw [e]; exact (mem_powersetCard.mp hY).2⟩

theorem covered_sum_support : (∑ Y ∈ X.powersetCard 5, (covered c Y).card) ≤ (covered c X).card := by
  calc
    _ ≤ ∑ Y ∈ X.powersetCard 5, ((covered c X).filter (fun p => support p=Y)).card := by
      apply sum_le_sum
      intro Y hY
      apply card_le_card
      intro p hp
      obtain ⟨hed,-⟩ := mem_filter.mp hp
      have e := mem_samePairs.mp hed
      have hsub := support_subset (fun T ht => (e.1 T ht).1)
      apply mem_filter.mpr
      exact ⟨covered_mono (mem_powersetCard.mp hY).1 hp,eq_of_subset_of_card_le hsub (by rw [e.2.2.2,(mem_powersetCard.mp hY).2])⟩
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le .. 

end LinkWedges
