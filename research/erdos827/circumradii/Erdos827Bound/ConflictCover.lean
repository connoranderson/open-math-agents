import WedgeDefs
import Erdos827Bound.Shadow

open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

theorem poor4_subset {X : Finset α} {c : Finset α → κ} :
    poor4 c X ⊆ X.powersetCard 4 := by
  classical
  intro Q hQ
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hQ
  obtain ⟨ht,_,_,hs⟩ := mem_samePairs.mp hp
  exact mem_powersetCard.mpr ⟨support_subset fun T hT => (ht T hT).1,hs⟩

theorem no_rainbow_coverage {X : Finset α} {c : Finset α → κ}
    (hbad : ∀ Y ⊆ X, #Y = 5 → ∃ T ⊆ Y, ∃ U ⊆ Y,
      #T = 3 ∧ #U = 3 ∧ c T = c U ∧ T ≠ U) :
    #(X.powersetCard 5) + #(covered c X) ≤ #(upperShadow X (poor4 c X)) + #(samePairs c X 5) := by
  classical
  let S := upperShadow X (poor4 c X)
  let P := samePairs c X 5
  let C := covered c X
  have hCP : C ⊆ P := filter_subset _ _
  have collect : X.powersetCard 5 ⊆ S ∪ (P \ C).image support := by
    intro Y hY
    by_cases hs : Y ∈ S
    · exact mem_union_left _ hs
    · obtain ⟨hy,hy5⟩ := mem_powersetCard.mp hY
      obtain ⟨T,ht,U,hu,ht3,hu3,hc,ne⟩ := hbad Y hy hy5
      let p : Finset (Finset α) := {T,U}
      have constr (k : ℕ) (h : #(T ∪ U) = k) : p ∈ samePairs c X k := by
        refine mem_samePairs.mpr ⟨?_,card_pair ne,?_,?_⟩
        · intro A ha
          rcases (by simpa [p] using ha : A = T ∨ A = U) with rfl|rfl
          · exact ⟨ht.trans hy,ht3⟩
          · exact ⟨hu.trans hy,hu3⟩
        · intro A ha B hb
          simp only [p,mem_insert,mem_singleton] at ha hb
          rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
        · simpa [p,support] using h
      have hun : T ∪ U ⊆ Y := union_subset ht hu
      have hle := card_le_card hun
      have hlt : 3 < #(T ∪ U) := by
        by_contra! h
        have e₁ : T = T ∪ U := eq_of_subset_of_card_le subset_union_left (by omega)
        have e₂ : U = T ∪ U := eq_of_subset_of_card_le subset_union_right (by omega)
        exact ne (e₁.trans e₂.symm)
      have hfour : #(T ∪ U) ≠ 4 := by
        intro h
        apply hs
        apply mem_filter.mpr
        exact ⟨hY,support p,mem_image.mpr ⟨p,constr 4 h,rfl⟩,by simpa [p,support] using hun⟩
      have heq : support p = Y := by
        simpa [p,support] using eq_of_subset_of_card_le hun (by omega)
      refine mem_union_right _ (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨constr 5 (by omega),?_⟩,heq⟩)
      intro hc
      apply hs
      exact mem_filter.mpr ⟨hY,heq ▸ (mem_filter.mp hc).2⟩
  have h := (card_le_card collect).trans (card_union_le _ _)
  have him := card_image_le (s := P \ C) (f := support)
  have hd := card_sdiff_add_card_eq_card hCP
  change #(X.powersetCard 5) + #C ≤ #S + #P
  omega

end Erdos827Bound
