import Erdos827Bound.Links

open Finset
namespace Erdos827Bound

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

abbrev Conflict (c : Finset α → κ) (Y T : Finset α) : Prop :=
  T ⊆ Y ∧ ∃ T' ⊆ Y, T'.card = 3 ∧ T' ≠ T ∧ c T' = c T

/-- Count each participating triangle once per five-set, even if it has several partners. -/
theorem participating_fives_le {X : Finset α} {c : Finset α → κ} (hX : #X = 62)
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2)
    {T : Finset α} (hTX : T ⊆ X) (hT : #T = 3) :
    #((X.powersetCard 5).filter (Conflict c · T)) ≤ 339 := by
  classical
  let B := {T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T}
  let V := X \ T
  let P := B.biUnion (fun T' => T' \ T)
  have hV : #V = 59 := by dsimp [V]; rw [card_sdiff_of_subset hTX, hX, hT]
  have hB : #B ≤ 3 := card_edge_sharing_le cap hTX hT
  have hP : #P ≤ 3 := by
    calc #P ≤ #B * 1 := card_biUnion_le_card_mul _ _ _ fun S hS => by
            obtain ⟨hSX, hi, _⟩ := mem_filter.mp hS
            have hS3 := (mem_powersetCard.mp hSX).2
            have H := card_sdiff_add_card_inter S T
            rw [inter_comm] at H
            omega
         _ ≤ 3 := by omega
  have hPV : P ⊆ V := by
    intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp (mem_filter.mp hS).1).1 (mem_sdiff.mp hz).1,
      (mem_sdiff.mp hz).2⟩
  obtain ⟨Q, hPQ, hQV, hQ⟩ := exists_subsuperset_card_eq hPV hP (by omega : 3 ≤ #V)
  let Z := X \ Q
  have hQX : Q ⊆ X := hQV.trans sdiff_subset
  have hTZ : T ⊆ Z := fun a ha => mem_sdiff.mpr ⟨hTX ha, fun hq => (mem_sdiff.mp (hQV hq)).2 ha⟩
  have hZ : #Z = 59 := by dsimp [Z]; rw [card_sdiff_of_subset hQX, hX, hQ]
  have capZ : ∀ A ⊆ Z, #A = 2 → ∀ k, #{z ∈ Z \ A | c (insert z A) = k} ≤ 2 := by
    intro A hA hA2 k
    refine (card_le_card (t := {z ∈ X \ A | c (insert z A) = k}) ?_).trans
      (cap A (hA.trans sdiff_subset) hA2 k)
    intro z hz
    obtain ⟨hzA, hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hzA).1).1,
      (mem_sdiff.mp hzA).2⟩, hc⟩
  let O := V.powersetCard 2 \ (V \ Q).powersetCard 2
  let D := {T' ∈ Z.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T}
  have hO : #O = 171 := by
    have hs : (V \ Q).powersetCard 2 ⊆ V.powersetCard 2 := fun p hp =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans sdiff_subset, (mem_powersetCard.mp hp).2⟩
    dsimp [O]
    rw [card_sdiff_of_subset hs, card_powersetCard, card_powersetCard, card_sdiff_of_subset hQV, hV, hQ]
    decide
  have hD : #D ≤ 168 := by
    have H := card_vertex_sharing_le capZ hTZ hT
    rwa [hZ] at H
  let f : Finset α → Finset α := fun W => W ∪ T
  have hs : (X.powersetCard 5).filter (Conflict c · T) ⊆ O.image f ∪ D.image f := by
    intro Y hY
    obtain ⟨hYX5, hTY, S, hSY, hS3, hne, hc⟩ := mem_filter.mp hY
    obtain ⟨hYX, hY5⟩ := mem_powersetCard.mp hYX5
    by_cases hYZ : Y ⊆ Z
    · have hu := card_le_card (union_subset hTY hSY)
      have hi := card_union_add_card_inter T S
      have hi3 : ¬3 ≤ #(T ∩ S) := by
        intro h
        have E : T ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hne (eq_of_subset_of_card_le (E ▸ inter_subset_left) (by omega))
      have hi2 : #(T ∩ S) ≠ 2 := by
        intro h
        have hSB : S ∈ B := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSY.trans hYX, hS3⟩, h, hc⟩
        have hd := card_sdiff_add_card_inter S T
        rw [inter_comm] at hd
        obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #(S \ T))
        have hPz : z ∈ P := mem_biUnion.mpr ⟨S, hSB, hz⟩
        have hq := hPQ hPz
        exact (mem_sdiff.mp (hYZ (hSY (mem_sdiff.mp hz).1))).2 hq
      have hi1 : #(T ∩ S) = 1 := by omega
      refine mem_union_right _ (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hSY.trans hYZ, hS3⟩, hi1, hc⟩, ?_⟩)
      change S ∪ T = Y
      rw [union_comm]
      exact eq_of_subset_of_card_le (union_subset hTY hSY) (by omega)
    · refine mem_union_left _ (mem_image.mpr ⟨Y \ T, mem_sdiff.mpr ⟨?_, ?_⟩,
          sdiff_union_of_subset hTY⟩)
      · exact mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr ⟨hYX (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩,
          by rw [card_sdiff_of_subset hTY, hY5, hT]⟩
      · intro hh
        apply hYZ
        intro z hz
        by_cases ht : z ∈ T
        · exact hTZ ht
        · exact mem_sdiff.mpr ⟨hYX hz, (mem_sdiff.mp ((mem_powersetCard.mp hh).1 (mem_sdiff.mpr ⟨hz, ht⟩))).2⟩
  calc _ ≤ #(O.image f ∪ D.image f) := card_le_card hs
       _ ≤ #(O.image f) + #(D.image f) := card_union_le _ _
       _ ≤ #O + #D := Nat.add_le_add card_image_le card_image_le
       _ ≤ 339 := by omega

theorem rainbow_five_62 {X : Finset α} {c : Finset α → κ} (hX : #X = 62)
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2) :
    ∃ Y ⊆ X, #Y = 5 ∧ ∀ T ⊆ Y, ∀ T' ⊆ Y, #T = 3 → #T' = 3 → c T = c T' → T = T' := by
  classical
  by_contra! hbad
  have d : #(X.powersetCard 5) * 2 ≤ #(X.powersetCard 3) * 339 := by
    refine card_mul_le_card_mul (Conflict c) ?_ fun T hT =>
      participating_fives_le hX cap (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2
    intro Y hY
    obtain ⟨hy, hy5⟩ := mem_powersetCard.mp hY
    obtain ⟨T, hT, S, hS, hT3, hS3, h, hne⟩ := hbad Y hy hy5
    rw [← card_pair hne]
    apply card_le_card
    intro U hU
    rcases mem_insert.mp hU with hUT | hUS
    · subst U
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT.trans hy, hT3⟩, hT, S, hS, hS3, hne.symm, h.symm⟩
    · have := mem_singleton.mp hUS
      subst U
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS.trans hy, hS3⟩, hS, T, hT, hT3, hne, h⟩
  rw [card_powersetCard, card_powersetCard, hX] at d
  exact (by decide : ¬ ((62).choose 5 * 2 ≤ (62).choose 3 * 339)) d

end Erdos827Bound
